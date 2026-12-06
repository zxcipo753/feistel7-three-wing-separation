#pragma once
#include "boundary_repair.hpp"
#include "row_law.hpp"
#include <unordered_map>

namespace three_wing {
enum class Policy { immediate, after_source, after_middle, before_source };
struct Variant {Policy timing; bool private_target; const char* name;};
inline constexpr std::array<Variant,8> variants{{
    {Policy::immediate,false,"proactive"},{Policy::after_source,false,"after_source"},
    {Policy::after_middle,false,"after_middle"},{Policy::immediate,true,"private_proactive"},
    {Policy::after_source,true,"private_after_source"},{Policy::after_middle,true,"private_after_middle"},
    {Policy::before_source,false,"before_source"},{Policy::before_source,true,"private_before_source"}
}};
struct Monitor {
    Index left_collars=0,right_collars=0,eligible=0,attempts=0,certified=0,impossible=0,cap=0;
};
class PrivateCache final : public PermutationPort {
    PermutationPort& pi;
    std::unordered_map<Index,Block> by_input,by_output;
    static Index key(Block p) {return (Index(p.first)<<32)|p.second;}
    void keep(Block x,Block y) {by_input.emplace(key(x),y); by_output.emplace(key(y),x);}
public:
    explicit PrivateCache(PermutationPort& p):pi(p) {}
    Block forward(Block x) override {
        auto old=by_input.find(key(x));
        if (old!=by_input.end()) return old->second;
        Block y=pi.forward(x); keep(x,y); return y;
    }
    Block backward(Block y) override {
        auto old=by_output.find(key(y));
        if (old!=by_output.end()) return old->second;
        Block x=pi.backward(y); keep(x,y); return x;
    }
    Block registered_forward(Block x) const {return by_input.at(key(x));}
    Block registered_backward(Block y) const {return by_output.at(key(y));}
    Index size() const {return by_input.size();}
};

struct Collar {
    Block input,output;
    bool left;
    Word l,a,near,far;
};

class ThreeWingRepair {
    Word N;
    unsigned cap;
    Policy policy;
    bool reference,private_target;
    std::array<std::size_t,2> consumed{};
    std::mt19937_64 rng;
    PrivateCache cache;
    deferred_boundary::BoundaryRepair guard;
    std::array<Table,8> visible;
    std::array<std::map<Word,std::vector<Collar>>,2> wait_index;
    std::array<std::vector<Collar>,2> wait_list;
    std::map<std::pair<Block,bool>,Demand> pending;
    std::map<Block,Block> certificates;
    Monitor log;
#ifdef FEISTEL_AUDIT
    std::set<Block> rejected, capped;
    using Notice=void(*)(void*,const Demand&,std::optional<Word>,std::optional<Word>,
                         const Table&,const Table&);
    Notice notice=nullptr;
    void* notice_context=nullptr;
#endif

    void publish(const Collar& t,Word value) {
        ++log.eligible;
        if (certificates.count(t.input)) return;
        Demand e{t.input,t.output,t.left,t.l,t.a,t.far^value,t.near};
        if (!pending.emplace(std::make_pair(t.input,t.left),e).second)
            throw std::logic_error("three-wing orientation published twice");
    }
    void collar(bool left,Word near,Word inner) {
        int outer=left?1:7, inside=left?2:6, opposite=8-outer, k=left?0:1;
        Word far=inner^visible[outer].at(near), a=near^visible[inside].at(inner);
        Block A,B;
        if (left) {A={far,near}; B=cache.forward(A); ++log.left_collars;}
        else {B={near,far}; A=cache.backward(B); ++log.right_collars;}
        Collar t{A,B,left,inner,a,left?B.first:A.second,left?B.second:A.first};
        std::optional<Word> known;
        if (private_target) known=guard.state().fixed(opposite,t.near);
        else {
            auto it=visible[opposite].find(t.near);
            if (it!=visible[opposite].end()) known=it->second;
        }
        if (known) publish(t,*known);
        else if (reference) wait_list[k].push_back(t);
        else wait_index[k][t.near].push_back(t);
    }
    void release(int k,Word near,Word word) {
        if (reference) {
            auto& old=wait_list[k];
            for (const auto& row:old) if (row.near==near) publish(row,word);
            old.erase(std::remove_if(old.begin(),old.end(),[&](const Collar& x){return x.near==near;}),old.end());
        } else {
            auto it=wait_index[k].find(near);
            if (it==wait_index[k].end()) return;
            for (const auto& row:it->second) publish(row,word);
            wait_index[k].erase(it);
        }
    }
    void boundary(int i,Word x,Word word) {
        if (i==1 || i==7) {
            bool left=i==1;
            for (auto [l,v]:visible[left?2:6]) collar(left,x,l);
            if (!private_target) release(left?1:0,x,word);
        } else if (i==2 || i==6) {
            bool left=i==2;
            for (auto [s,v]:visible[left?1:7]) collar(left,s,x);
        }
    }
    void private_births() {
        for (int k=0;k<2;++k) {
            int outer=k==0?7:1;
            auto& count=consumed[k];
            std::size_t size=guard.state().outer_size(outer);
            if (count==size) continue;
            if (reference) {
                auto& list=wait_list[k];
                list.erase(std::remove_if(list.begin(),list.end(),[&](const Collar& row) {
                    auto value=guard.state().fixed(outer,row.near);
                    if (!value) return false;
                    publish(row,*value);
                    return true;
                }),list.end());
            } else {
                const auto& births=guard.state().new_outer(outer);
                for (std::size_t j=count;j<size;++j) release(k,births.at(j).first,births[j].second);
            }
            count=size;
        }
    }
    bool ready(const Demand& e) const {
        if (policy==Policy::immediate) return true;
        auto s=visible[e.source_round()].find(e.a);
        if (s==visible[e.source_round()].end()) return false;
        return policy!=Policy::after_middle || visible[4].count(e.l^s->second);
    }
    void complete(const Demand& e) {
        ++log.attempts;
        auto& state=guard.state();
        auto b=state.fixed(e.source_round(),e.a),c=state.fixed(e.inner_round(),e.d);
        if (b) *b^=e.l;
        if (c) *c^=e.u;
        Table mid=state.fixed_table(4), dst=state.fixed_table(e.destination_round());
        RowLaw law(N,e,b,c,mid,dst,reference);
        Mass total=law.total();
        if (!total) {
            ++log.impossible;
#ifdef FEISTEL_AUDIT
            rejected.insert(e.input);
            if (notice) notice(notice_context,e,b,c,mid,dst);
#endif
            return;
        }
        auto rank=row_rank(rng,total,cap);
        if (!rank) {
            ++log.cap;
#ifdef FEISTEL_AUDIT
            capped.insert(e.input);
#endif
            return;
        }
        auto [x,y]=law.unrank(*rank);
        state.certify({{{e.source_round(),e.a,e.l^x},{4,x,e.a^y},
                        {e.destination_round(),y,e.d^x},{e.inner_round(),e.d,e.u^y}}});
        certificates.emplace(e.input,e.output);
        ++log.certified;
    }
    void process(int imminent=0,Word address=0) {
        for (auto it=pending.begin();it!=pending.end();) {
            const Demand& e=it->second;
            if (certificates.count(e.input)) {it=pending.erase(it); continue;}
            bool requested=imminent==e.source_round() && address==e.a;
            if (!requested && !ready(e)) {++it; continue;}
            complete(e);
            it=pending.erase(it);
        }
    }
public:
    ThreeWingRepair(int n,PermutationPort& p,Index seed,Index selection_seed,Policy timing,
                    bool independent=false,bool use_private_target=false,bool trace=false)
        :N(mask_for(n)+1),cap(2*n+32),policy(timing),reference(independent),private_target(use_private_target),
         rng(selection_seed),cache(p),guard(n,cache,seed,trace) {}
    Word query(int i,Word x) {
        if (policy==Policy::before_source && (i==3 || i==5) && x<N && !visible[i].count(x))
            process(i,x);
        Word y=guard.query(i,x);
        if (visible.at(i).emplace(x,y).second) {
            boundary(i,x,y);
            if (private_target) private_births();
            process();
        }
        return y;
    }
#ifdef FEISTEL_AUDIT
    void observe_empty(void* context,Notice observe) {notice_context=context; notice=observe;}
    unsigned coverage(Block key) const {
        if (certificates.count(key)) return 4;
        if (rejected.count(key)) return 3;
        if (capped.count(key)) return 2;
        if (pending.count({key,false}) || pending.count({key,true})) return 1;
        return 0;
    }
    const char* last_public_law() const {return guard.state().last_law();}
    Index last_public_width() const {return guard.state().last_width();}
    Table audit_fixed_table(int i) const {return guard.state().fixed_table(i);}
    std::optional<Word> audit_cell(int i,Word x) const {return guard.state().fixed(i,x);}
#endif
    const Monitor& metrics() const {return log;}
    const auto& stats() const {return guard.stats();}
    const auto& public_tables() const {return visible;}
    Index physical() const {return cache.size();}
    Index logical() const {return guard.probes()+log.left_collars+log.right_collars;}
    void check() const {
        guard.check();
        Index L=visible[1].size()*visible[2].size(), R=visible[7].size()*visible[6].size(),Q=0;
        for (const auto& t:visible) Q+=t.size();
        if (log.left_collars!=L || log.right_collars!=R || log.eligible>L+R ||
            log.attempts>log.eligible || log.attempts!=log.certified+log.cap+log.impossible ||
            log.certified!=certificates.size() || physical()>12*Q*Q+L+R ||
            logical()>12*Q*Q+2*L+R) throw std::logic_error("three-wing accounting");
#ifdef FEISTEL_AUDIT
        if (reference) {
            Index matched=0;
            auto known=[&](int i,Word v) {
                return private_target?guard.state().fixed(i,v).has_value():visible[i].count(v)!=0;
            };
            for (auto [s,y1]:visible[1]) for (auto [l,y2]:visible[2]) {
                Block input{l^y1,s};
                if (!known(7,cache.registered_forward(input).first)) continue;
                ++matched;
                if (!coverage(input)) throw std::logic_error("uncounted forward match");
            }
            for (auto [u,y7]:visible[7]) for (auto [d,y6]:visible[6]) {
                Block input=cache.registered_backward({u,d^y7});
                if (!known(1,input.second)) continue;
                ++matched;
                if (!coverage(input)) throw std::logic_error("uncounted backward match");
            }
            if (matched!=log.eligible) throw std::logic_error("independent three-wing census");
        }
#endif
        for (auto [p,wanted]:certificates) {
            auto [x,y]=p;
            for (int i=1;i<=7;++i) {
                auto f=guard.state().fixed(i,y);
                if (!f) throw std::logic_error("missing certified wire");
                Word next=x^*f; x=y; y=next;
            }
            if (Block{x,y}!=wanted) throw std::logic_error("inconsistent certified row");
        }
    }
};
}
