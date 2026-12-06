#pragma once
#include "online.hpp"
#include <optional>
#include "observe.hpp"
#include "guide.hpp"
#include <string>

namespace observed_sweep {
using namespace feistel;

struct Cell { Word value; bool from_query, returned; };
struct Row { Word a, b, c; }; // x3, x4, x5
struct Wing { Word inner, before; }; // x2,x3 on the left; reflected on the right
struct Attempt { Index probe = 0; std::string conflict; };
struct Failure { int trigger; Word l, d; std::size_t ordinal; Attempt forward, backward; };
struct Edge { Word l, d; };
struct Counts {
    Index tasks = 0, unresolved = 0, probes = 0, writes = 0;
    Index groups = 0, forced = 0, weighted = 0, support_empty = 0, cap = 0;
    Index boundary_probes = 0, reservations = 0, empty_fixed = 0, empty_middle = 0;
    Index retries = 0, fixed_obstruction = 0;
};

struct Plan {
    Word b, incoming, u, z;
    Block source;
    Row row;
    bool deferred = false;
};

// Only the proof game supplies this interface. Input and return use the
// same orientation as Sweep::probe. Looking up a missing key never fills it.
struct KnownPermutationPairs {
    virtual std::optional<Block> known(Block input, bool left) const = 0;
    virtual ~KnownPermutationPairs() = default;
};
struct ExceptionalReceipt : std::runtime_error {
    ExceptionalReceipt() : std::runtime_error("exceptional fresh proof-game receipt") {}
};
#ifdef FEISTEL_AUDIT
struct CanonicalCells {
    virtual Word take(int round, Word address) = 0;
    virtual ~CanonicalCells() = default;
};
#endif

// Conditional support for one newly requested middle value. No oracle access.
class Support {
    Word mask;
    std::map<Word, unsigned> hits;
    std::set<Word> forbidden;
    std::optional<Word> forced;
    bool incompatible = false;
public:
    explicit Support(Word m) : mask(m) {}
    void force(Word v) {
        if (forced && *forced != v) incompatible = true;
        forced = v;
    }
    void exclude(Word v) { forbidden.insert(v); }
    void reuse(Word v) { ++hits[v]; }
    void reject_all() { incompatible = true; }
    bool empty() const {
        return incompatible || (forced && forbidden.count(*forced)) || forbidden.size()==Index(mask)+1;
    }
#ifdef FEISTEL_AUDIT
    bool admits_uniform_branch(Word v) const {
        return !incompatible && !forced && hits.empty() && !forbidden.count(v);
    }
#endif

    Index flat_size() const {return Index(mask)+1-forbidden.size();}
    struct Choice { std::optional<Word> value; bool forced = false, weighted = false, cap = false; };
    Choice sample(std::mt19937_64& rng, unsigned limit) const {
        if (incompatible) return {};
        if (forced) return {forbidden.count(*forced) ? std::nullopt : forced, true};
        Index size = Index(mask) + 1;
        if (forbidden.size() == size) return {};
        std::vector<Word> top;
        unsigned height = 0;
        for (const auto& [v, h] : hits) if (!forbidden.count(v)) {
            if (h > height) { top.clear(); height = h; }
            if (h == height) top.push_back(v);
        }
        // Rejection from a dyadic range with a finite cap. Raw words are free
        // simulation coins. Each call succeeds with probability at least 1/2.
        auto below = [&](Index bound) -> std::optional<Index> {
            if (bound == 1) return 0;
            Index m = 1;
            while (m < bound) m <<= 1;
            for (unsigned j = 0; j < limit; ++j) {
                Index k = rng() & (m - 1);
                if (k < bound) return k;
            }
            return std::nullopt;
        };
        if (!height) {
            auto rank = below(size - forbidden.size());
            if (!rank) return {std::nullopt, false, false, true};
            Index v = *rank;
            for (Word x : forbidden) { if (x > v) break; ++v; }
            return {Word(v)};
        }
        for (unsigned j = 0; j < limit; ++j) {
            auto index = below(top.size() + 1);
            if (!index) return {std::nullopt, false, true, true};
            if (*index < top.size()) {
                trace_log::event("maximum",top[*index],top.size(),height);
                return {top[*index],false,true};
            }
            Word v = Word(rng()) & mask;
            if (forbidden.count(v)) continue;
            auto it = hits.find(v);
            unsigned h = it == hits.end() ? 0 : it->second;
            if (h == height) continue;
            bool keep = true;
            for (unsigned k = h + 1; k < height; ++k)
                if ((Word(rng()) & mask) != 0) { keep = false; break; }
            if (keep) return {v, false, true};
        }
        return {std::nullopt, false, true, true};
    }
};

class Sweep {
    int r, bits;
    Word mask;
    PermutationPort& pi;
    std::mt19937_64 rng;
    bool grouped, trace, boundary, retry, check_inner;
    const KnownPermutationPairs* journal;
    bool skip_irrelevant;
    std::array<std::map<Word, Cell>,8> f;
    std::array<std::map<Word, Word>,8> reserved;
    std::array<std::vector<Block>,2> outer_births;
#ifdef FEISTEL_AUDIT
    const char* public_law="existing";
    Index public_width=0;
    void record_law(const char* name,Index width) {public_law=name; public_width=width;}
#else
    void record_law(const char*,Index) {}
#endif
    Counts count;
    std::vector<Edge> edge_list;
    std::map<Block, Failure> failed;
#ifdef FEISTEL_AUDIT
    CanonicalCells* guide = nullptr;
#endif
    Word draw_at([[maybe_unused]] int i, [[maybe_unused]] Word x) {
#ifdef FEISTEL_AUDIT
        if (guide) return guide->take(i,x);
#endif
        if (cylinder::current) {
            ++cylinder::current->raw_draws;
            return cylinder::current->values.at(i).at(x);
        }
        return Word(rng()) & mask;
    }
    Support::Choice choose(const Support& s, [[maybe_unused]] int i, [[maybe_unused]] Word x) {
#ifdef FEISTEL_AUDIT
        if (guide) {
            Word v=guide->take(i,x);
            if (!s.admits_uniform_branch(v)) throw std::logic_error("canonical branch excluded or weighted");
            return {v};
        }
#endif
        auto value=s.sample(rng,unsigned(2*bits+32));
        if (value.value) record_law(value.forced?"forced":value.weighted?"weighted":"flat",
                                    value.forced?1:value.weighted?0:s.flat_size());
        return value;
    }

    void install(int i, Word x, Word y, bool direct = false) {
        auto [it, fresh] = f[i].emplace(x, Cell{y, direct, direct});
        if (!fresh && it->second.value != y) throw std::logic_error("conflicting commit");
        if (fresh && (i==1 || i==7)) outer_births[i==1?0:1].emplace_back(x,y);
        if (fresh) trace_log::event("write",i,x,y,direct);
        count.writes += fresh;
    }
    std::vector<Row> discover(int i, Word x) const {
        std::vector<Row> rows;
        if (r == 6 && i == 3) {
            for (const auto& [b, v] : f[4]) rows.push_back({x,b,x ^ v.value});
        } else if (r == 6 && i == 4) {
            for (const auto& [a, v] : f[3]) rows.push_back({a,x,a ^ f[4].at(x).value});
        } else if (r == 7 && (i == 3 || i == 5)) {
            for (const auto& [b,v] : f[4]) {
                Word other = x ^ v.value;
                if (i == 3 && f[5].count(other)) rows.push_back({x,b,other});
                if (i == 5 && f[3].count(other)) rows.push_back({other,b,x});
            }
        } else if (r == 7 && i == 4) {
            Word v = f[4].at(x).value;
            if (f[3].size() <= f[5].size()) {
                for (const auto& [a,y] : f[3]) if (f[5].count(a ^ v)) rows.push_back({a,x,a ^ v});
            } else {
                for (const auto& [c,y] : f[5]) if (f[3].count(c ^ v)) rows.push_back({c ^ v,x,c});
            }
        }
        return rows;
    }
    Wing wing(Row t, bool left) const {
        if (left) return {t.b ^ f[3].at(t.a).value, t.a};
        if (r == 6) return {t.c, t.b};
        return {t.b ^ f[5].at(t.c).value, t.c};
    }
    int inner(bool left) const { return left ? 2 : r-1; }
    int outer(bool left) const { return left ? 1 : r; }
    int depth(Wing w, bool left) const {
        auto it = f[inner(left)].find(w.inner);
        if (it == f[inner(left)].end()) return 0;
        return 1 + int(f[outer(left)].count(w.before ^ it->second.value));
    }
    // Compute the input to the permutation in the oriented coordinate system.
    // Cache proposals across attempts. Only actual writes are committed.
    Block source(Wing w, bool left, std::map<Key,Word>& pending, std::map<Key,Word>& proposals) {
        auto val = [&](int i, Word x) -> Word {
            auto old = f[i].find(x);
            if (old != f[i].end()) return old->second.value;
            Key key{i,x};
            auto it = proposals.find(key);
            if (it == proposals.end()) it = proposals.emplace(key,draw_at(i,x)).first;
            pending.emplace(key,it->second);
            return it->second;
        };
        Word near = w.before ^ val(inner(left), w.inner);
        Word far = w.inner ^ val(outer(left), near);
        return {far,near};
    }
    // Oriented return (outer-round address, terminal word).
    Block probe(Block input, bool left) {
        ++count.probes;
        if (left) return pi.forward(input);
        Block pre = pi.backward({input.second,input.first});
        return {pre.second,pre.first};
    }
    bool put(int i, Word x, Word v, std::map<Key,Word>& pending, Attempt& a) const {
        auto old = f[i].find(x);
        if (old != f[i].end() && old->second.value != v) {
            if (trace) {
                if (!a.conflict.empty()) a.conflict += "+";
                a.conflict += "F" + std::to_string(i) + "/";
                a.conflict += old->second.from_query ? "direct" :
                              old->second.returned ? "internal_public" : "internal_private";
            }
            return false;
        }
        auto [it, added] = pending.emplace(Key{i,x},v);
        return added || it->second == v;
    }
    void commit(const std::map<Key,Word>& p) {
        for (const auto& [key,v] : p) install(key.first,key.second,v);
    }
#ifdef FEISTEL_AUDIT
    void verify_row(Row t,bool from_left,Block input,Block target) const {
        if ((t.a ^ f[4].at(t.b).value)!=t.c) throw std::logic_error("middle recurrence");
        auto external = [&](bool left) {
            Wing w=wing(t,left);
            Word near=w.before ^ f[inner(left)].at(w.inner).value;
            return Block{w.inner ^ f[outer(left)].at(near).value,near};
        };
        if (external(from_left)!=input || external(!from_left)!=Block{target.second,target.first})
            throw std::logic_error("committed path disagrees with oracle receipt");
    }
#endif
    bool one(Row t, bool from_left, std::map<Key,Word>& proposals, Attempt& a) {
        std::map<Key,Word> pending;
        Block input=source(wing(t,from_left),from_left,pending,proposals);
        Wing dst = wing(t,!from_left);
        auto known = journal ? journal->known(input,from_left) : std::nullopt;
        if (journal && !known && f[inner(!from_left)].count(dst.inner)) return false;
        auto [u,z] = known ? *known : probe(input,from_left);
        if (journal && !known && f[outer(!from_left)].count(u)) throw ExceptionalReceipt{};
        a.probe = count.probes;
        bool p = put(inner(!from_left),dst.inner,dst.before ^ u,pending,a);
        bool q = put(outer(!from_left),u,dst.inner ^ z,pending,a);
        trace_log::event("single",t.a,t.b,t.c,from_left,input.first,input.second,u,z,dst.inner,
                         dst.before^u,dst.inner^z,p,q,a.conflict);
        if (!(p && q)) return false;
        commit(pending);
#ifdef FEISTEL_AUDIT
        verify_row(t,from_left,input,{u,z});
#endif
        return true;
    }
    void greedy(const std::vector<Row>& rows, int trigger) {
        for (Row t : rows) {
            Wing l=wing(t,true), d=wing(t,false);
            ++count.tasks;
            if (trace) edge_list.push_back({l.inner,d.inner});
            bool left = depth(l,true) >= depth(d,false);
            std::map<Key,Word> proposals;
            Attempt forward,backward;
            if (one(t,left,proposals,left?forward:backward) ||
                one(t,!left,proposals,left?backward:forward)) continue;
            ++count.unresolved;
            if (trace) failed.emplace(Block{t.a,t.b},Failure{trigger,l.inner,d.inner,
                                                edge_list.size(),forward,backward});
        }
    }
    // The rightmost centre query uses the left source. For F3 reverse.
    bool group(int i, Word x, const std::vector<Row>& rows,bool& can_retry,std::optional<Word> required) {
        bool left = i != 3;
        ++count.groups;
        std::map<Key,Word> pending,proposals;
        std::map<Word,Word> intercepts;
        std::vector<Plan> plans;
        Support support(mask);
        if (required) support.force(*required);
        auto constrain = [&](Support& allowed,std::map<Word,Word>& joins,Word offset,Word u,Word z) {
            Word intercept = offset ^ z;
            auto [it,inserted] = joins.emplace(u,intercept);
            if (!inserted && it->second != intercept) allowed.reject_all();
            auto fixed = f[outer(!left)].find(u);
            if (fixed != f[outer(!left)].end()) allowed.force(intercept ^ fixed->second.value);
            for (const auto& [addr,cell] : f[inner(!left)]) {
                Word y = offset ^ addr;
                if (cell.value == (x ^ u)) allowed.reuse(y);
                else allowed.exclude(y);
            }
        };
        auto unmatched = [&](Support& allowed, Word offset) {
            for (const auto& [addr,cell] : f[inner(!left)]) allowed.exclude(offset ^ addr);
        };
        for (Row t : rows) {
            Block input=source(wing(t,left),left,pending,proposals);
            Word offset = r == 6 && left ? t.a : t.b;
            auto reply = journal ? journal->known(input,left) : std::optional<Block>{probe(input,left)};
            if (reply) {
                auto [u,z] = *reply;
                trace_log::event("planned",i,x,t.a,t.b,t.c,input.first,input.second,u,z);
                constrain(support,intercepts,offset,u,z);
                plans.push_back({offset,x,u,z,input,t,false});
            } else {
                unmatched(support,offset);
                plans.push_back({offset,x,0,0,input,t,true});
            }
        }
        auto c = choose(support,i,x);
        trace_log::event("group",i,x,rows.size(),c.value?int(*c.value):-1,c.forced,c.weighted,c.cap,
                         required?int(*required):-1,support.flat_size(),pending.size());
        if (!c.value) {
            if (c.cap) ++count.cap; else ++count.support_empty;
            if (!c.cap && pending.empty()) ++count.empty_fixed;
            if (retry && !c.cap) {
                Support pinned(mask);
                std::map<Word,Word> joins;
                if (required) pinned.force(*required);
                for (const auto& p : plans) if (depth(wing(p.row,left),left)==2) {
                    if (p.deferred) unmatched(pinned,p.b);
                    else constrain(pinned,joins,p.b,p.u,p.z);
                }
                if (pinned.empty()) ++count.fixed_obstruction;
                else can_retry = !pending.empty();
            }
            return false;
        }
        count.forced += c.forced; count.weighted += c.weighted;
        if (journal) {
            std::set<Word> excluded_near;
            for (const auto& [addr,cell] : f[outer(!left)]) excluded_near.insert(addr);
            for (const auto& [addr,cell] : f[inner(!left)]) excluded_near.insert(x ^ cell.value);
            for (const auto& p : plans) if (!p.deferred) excluded_near.insert(p.u);
            for (auto& p : plans) if (p.deferred) {
                auto [u,z] = probe(p.source,left);
                if (!excluded_near.insert(u).second) throw ExceptionalReceipt{};
                p.u=u;
                p.z=z;
            }
        }
        for (Plan p : plans) {
            Word d = p.b ^ *c.value;
            Attempt check;
            if (!put(inner(!left),d,p.incoming ^ p.u,pending,check) ||
                !put(outer(!left),p.u,d ^ p.z,pending,check))
                throw std::logic_error("conditional support invariant");
        }
        install(i,x,*c.value,true);
        commit(pending);
#ifdef FEISTEL_AUDIT
        for (auto p : plans) {
            if (r==6 && left) p.row.c=p.row.a ^ *c.value;
            verify_row(p.row,left,p.source,{p.u,p.z});
        }
#endif
        count.tasks += rows.size();
        if (trace) for (Row t : rows) {
            if (r == 6 && left) t.c = t.a ^ *c.value;
            edge_list.push_back({wing(t,true).inner,wing(t,false).inner});
        }
        return true;
    }

    // At a fresh F4 address, a fully known source collar can already impose
    // an obligation on the opposite side. Only known source cells are read.
    // Reserved centre entries do not trigger further discovery.
    bool anchored_middle(Word b) {
        struct Obligation { bool left; Word offset, inner_addr, exposed; };
        std::vector<Obligation> obligations;
        std::map<Key,Word> intercepts;
        Support support(mask);
        auto held=reserved[4].find(b);
        if (held!=reserved[4].end()) support.force(held->second);
        bool excluded_by_inner=false;
        for (bool left : {true,false}) {
            int src_center = left ? 3 : 5, dst_center = left ? 5 : 3;
            for (const auto& [v, val] : f[src_center]) {
                Wing w{b ^ val.value,v};
                if (depth(w,left) != 2) continue;
                if (skip_irrelevant && f[outer(!left)].empty() &&
                    (!check_inner || f[inner(!left)].empty() ||
                     (f[dst_center].empty() && reserved[dst_center].empty()))) continue;
                Word near = w.before ^ f[inner(left)].at(w.inner).value;
                Word far = w.inner ^ f[outer(left)].at(near).value;
                ++count.boundary_probes;
                auto receipt = journal ? journal->known({far,near},left)
                                       : std::optional<Block>{probe({far,near},left)};
                auto ext = receipt ? f[outer(!left)].find(receipt->first) : f[outer(!left)].end();
                if (check_inner && ext == f[outer(!left)].end()) {
                    // If F5(c) and F6(b xor F5(c)) are already known, y=v xor c
                    // selects that route. Its near output must equal u even when
                    // the outermost target cell has never been queried.
                    auto check = [&](Word c,Word fixed) {
                        auto inner_cell=f[inner(!left)].find(b ^ fixed);
                        if (inner_cell!=f[inner(!left)].end() &&
                            (!receipt || inner_cell->second.value!=(c ^ receipt->first))) {
                            support.exclude(v ^ c);
                            excluded_by_inner=true;
                        }
                    };
                    for (const auto& [addr,cell] : f[dst_center]) check(addr,cell.value);
                    for (const auto& [addr,fixed] : reserved[dst_center])
                        if (!f[dst_center].count(addr)) check(addr,fixed);
                }
                if (ext == f[outer(!left)].end()) continue;
                auto [u,z] = *receipt;
                Word d = z ^ ext->second.value;
                Word intercept = v ^ u;
                auto [where, fresh] = intercepts.emplace(Key{inner(!left),d},intercept);
                if (!fresh && where->second != intercept) support.reject_all();
                auto in = f[inner(!left)].find(d);
                if (in != f[inner(!left)].end()) support.force(intercept ^ in->second.value);
                auto record = [&](Word addr,Word fixed) {
                    if (fixed == (b ^ d)) support.reuse(v ^ addr);
                    else support.exclude(v ^ addr);
                };
                for (const auto& [addr,cell] : f[dst_center]) record(addr,cell.value);
                for (const auto& [addr,fixed] : reserved[dst_center])
                    if (!f[dst_center].count(addr)) record(addr,fixed);
                obligations.push_back({left,v,d,u});
            }
        }
        if (obligations.empty() && !excluded_by_inner) return false;
        auto choice = choose(support,4,b);
        trace_log::event("anchor",b,obligations.size(),choice.value?int(*choice.value):-1,
                         choice.forced,choice.weighted,choice.cap);
        if (!choice.value) {
            if (choice.cap) ++count.cap; else ++count.empty_middle;
            return false;
        }
        Word y = *choice.value;
        install(4,b,y,true);
        for (auto o : obligations) {
            Word dst = o.offset ^ y;
            int j = o.left ? 5 : 3;
            install(inner(!o.left),o.inner_addr,dst ^ o.exposed);
            if (f[j].count(dst)) {
                if (f[j].at(dst).value != (b ^ o.inner_addr)) throw std::logic_error("fixed centre");
            } else {
                auto [it, added] = reserved[j].emplace(dst,b ^ o.inner_addr);
                if (it->second != (b ^ o.inner_addr)) throw std::logic_error("inconsistent reservation");
                if (added) trace_log::event("reserve",j,dst,b^o.inner_addr);
                count.reservations += added;
            }
        }
        return true;
    }
public:
    Sweep(int rounds,int n,PermutationPort& p,Index seed,bool posterior,bool audit,bool pin=false,
          bool again=false,bool inspect_inner=false,const KnownPermutationPairs* lookup=nullptr,
          bool omit_irrelevant=false)
        : r(rounds),bits(n),mask(mask_for(n)),pi(p),rng(seed),grouped(posterior),trace(audit),
          boundary(pin),retry(again),check_inner(inspect_inner),journal(lookup),skip_irrelevant(omit_irrelevant) {
        if ((r != 6 && r != 7) || (pin && (r != 7 || !posterior))) throw std::invalid_argument("rounds");
        if (lookup && (r!=7 || !inspect_inner || !again || !pin || !posterior || audit))
            throw std::invalid_argument("journal requires the untraced seven-round lookahead proof game");
    }
    Word query(int i,Word x,std::optional<Word> wing_constraint=std::nullopt) {
        if (i < 1 || i > r || x > mask) throw std::out_of_range("query");
        if (wing_constraint && (r!=7 || !grouped || (i!=3 && i!=5) || *wing_constraint>mask))
            throw std::invalid_argument("invalid wing constraint");
        record_law("existing",0);
        auto it=f[i].find(x);
        if (it != f[i].end()) { it->second.returned=true; return it->second.value; }
        if (grouped && (i==3 || i==r-2)) {
            auto promise=reserved[i].find(x);
            if (promise!=reserved[i].end()) wing_constraint=promise->second;
            std::vector<Row> rows;
            if (r==6 && i==4) {
                for (const auto& [a,cell] : f[3]) rows.push_back({a,x,0});
            } else rows=discover(i,x);
            for (int attempt=0; !rows.empty() && attempt<(retry?8:1); ++attempt) {
                bool can_retry=false;
                if (attempt) ++count.retries;
                if (group(i,x,rows,can_retry,wing_constraint)) return f[i].at(x).value;
                if (!can_retry) break;
            }
            record_law(wing_constraint?"prescribed":"flat",wing_constraint?1:Index(mask)+1);
            install(i,x,wing_constraint?*wing_constraint:draw_at(i,x),true);
            greedy(discover(i,x),i);
        } else {
            if (!(boundary && i==4 && anchored_middle(x))) {
                auto held=reserved[i].find(x);
                record_law(held==reserved[i].end()?"flat":"prescribed",held==reserved[i].end()?Index(mask)+1:1);
                install(i,x,held==reserved[i].end()?draw_at(i,x):held->second,true);
            }
            greedy(discover(i,x),i);
        }
        return f[i].at(x).value;
    }
    std::optional<Word> fixed(int i,Word x) const {
        auto value=f[i].find(x);
        if (value!=f[i].end()) return value->second.value;
        auto held=reserved[i].find(x);
        if (held!=reserved[i].end()) return held->second;
        return {};
    }
    const std::vector<Block>& new_outer(int i) const {return outer_births[i==1?0:1];}
    std::size_t outer_size(int i) const {return f[i].size();}
    Table fixed_table(int i) const {
        Table result=reserved[i];
        for (const auto& [x,cell]:f[i]) {
            auto [it,fresh]=result.emplace(x,cell.value);
            if (!fresh && it->second!=cell.value) throw std::logic_error("reservation mismatch");
        }
        return result;
    }
    void certify(const std::array<std::tuple<int,Word,Word>,4>& cells) {
        for (auto [i,x,v]:cells) {
            auto old=fixed(i,x);
            if (old && *old!=v) throw std::logic_error("conflicting certificate");
        }
        for (auto [i,x,v]:cells) if (!fixed(i,x)) {
            if (i>=3 && i<=5) {reserved[i].emplace(x,v); trace_log::event("reserve",i,x,v);}
            else install(i,x,v);
        }
    }
#ifdef FEISTEL_AUDIT
    const char* last_law() const {return public_law;}
    Index last_width() const {return public_width;}
#endif
    const Counts& stats() const { return count; }
    const auto& failures() const { return failed; }
    const auto& edges() const { return edge_list; }
#ifdef FEISTEL_AUDIT
    void audit_guide(CanonicalCells& cells) {
        if (!journal || count.writes) throw std::logic_error("guide requires a new intermediate game");
        guide=&cells;
    }
    std::array<Table,8> audit_tables() const {
        std::array<Table,8> result;
        for (int i=1;i<=r;++i) for (const auto& [x,cell]:f[i]) result[i].emplace(x,cell.value);
        return result;
    }
    const auto& audit_reservations() const { return reserved; }
#endif
    void verify_tasks() const {
        Index actual=0;
        for (const auto& [a,v] : f[3]) for (const auto& [b,w] : f[4])
            actual += r==6 || f[5].count(a ^ w.value);
        Index extra_limit = f[4].size() * (f[3].size()+f[5].size());
        if (actual != count.tasks || count.probes > (retry?10:3)*count.tasks + count.boundary_probes ||
            count.boundary_probes > extra_limit || count.reservations > count.boundary_probes)
            throw std::logic_error("task or query bound");
    }
};
} // namespace observed_sweep
