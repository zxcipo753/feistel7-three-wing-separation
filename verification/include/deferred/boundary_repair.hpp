#pragma once
#include "sweep.hpp"

namespace deferred_boundary {
using namespace deferred_sweep;

// Values on adjacent vertices must have XOR equal to the edge label.
class OutsideEquations {
    std::map<Key,std::vector<std::pair<Key,Word>>> incident;
public:
    struct Solution { bool consistent; std::optional<Word> forced; };
    void link(Word a,Word c,Word shift) {
        Key left{3,a},right{5,c};
        incident[left].push_back({right,shift});
        incident[right].push_back({left,shift});
    }
    Solution solve(Key start,const std::array<Table,8>& pins) const {
        std::map<Key,Word> offset{{start,0}};
        std::vector<Key> pending{start};
        std::optional<Word> root;
        while (!pending.empty()) {
            Key k=pending.back();
            pending.pop_back();
            Word shift=offset.at(k);
            auto pin=pins[k.first].find(k.second);
            if (pin!=pins[k.first].end()) {
                Word value=pin->second ^ shift;
                if (root && *root!=value) return {false,{}};
                root=value;
            }
            auto neighbors=incident.find(k);
            if (neighbors==incident.end()) continue;
            for (const auto& [other,label]:neighbors->second) {
                Word delta=shift ^ label;
                auto [it,added]=offset.emplace(other,delta);
                if (added) pending.push_back(other);
                else if (it->second!=delta) return {false,{}};
            }
        }
        return {true,root};
    }
};

#ifdef FEISTEL_AUDIT
struct BoundaryLinkObserver {
    virtual void before_link(Word a,Word c,Word l,Word d,const std::array<Table,8>& visible)=0;
    virtual ~BoundaryLinkObserver()=default;
};
#endif
// Standard simulator: only its own queries to the permutation are cached.
// A newly requested centre wing is constrained even after other F4 entries.
class BoundaryRepair {
    Sweep base;
    PermutationPort& pi;
    Word mask;
    std::array<Table,8> visible;
    OutsideEquations graph;
    struct Entry {Word l,a,u,z;};
    std::map<Word,std::vector<Entry>> need_outer,need_inner;
    Index extra_probes=0;
#ifdef FEISTEL_AUDIT
    BoundaryLinkObserver* observer=nullptr;
#endif
    void use_inner(const Entry& e,Word d,Word f6) {
#ifdef FEISTEL_AUDIT
        if (observer) observer->before_link(e.a,e.u^f6,e.l,d,visible);
#endif
        graph.link(e.a,e.u^f6,e.l^d);
    }
    void use_outer(const Entry& e,Word f7) {
        Word d=e.z^f7;
        auto inner=visible[6].find(d);
        if (inner==visible[6].end()) need_inner[d].push_back(e);
        else use_inner(e,d,inner->second);
    }
    void new_left(Word s,Word l) {
        auto [u,z]=pi.forward({l^visible[1].at(s),s});
        ++extra_probes;
        Entry e{l,s^visible[2].at(l),u,z};
        auto outer=visible[7].find(u);
        if (outer==visible[7].end()) need_outer[u].push_back(e);
        else use_outer(e,outer->second);
    }
    void new_boundary(int i,Word x,Word y) {
        if (i==1) for (const auto& [l,v]:visible[2]) new_left(x,l);
        if (i==2) for (const auto& [s,v]:visible[1]) new_left(s,x);
        if (i==7) {
            auto it=need_outer.find(x);
            if (it!=need_outer.end()) {
                for (const auto& e:it->second) use_outer(e,y);
                need_outer.erase(it);
            }
        } else if (i==6) {
            auto it=need_inner.find(x);
            if (it!=need_inner.end()) {
                for (const auto& e:it->second) use_inner(e,x,y);
                need_inner.erase(it);
            }
        }
    }
public:
    Index forced=0, inconsistent_components=0, prior_conflicts=0;
    BoundaryRepair(int n,PermutationPort& p,Index seed,bool trace=false)
        : base(7,n,p,seed,true,trace,true,true,true,nullptr,true),pi(p),mask(mask_for(n)) {}
#ifdef FEISTEL_AUDIT
    const Sweep& audit_sweep() const {return base;}
    void audit_links(BoundaryLinkObserver& log) {observer=&log;}
#endif
    Word query(int i,Word x) {
        if (i<1 || i>7 || x>mask) throw std::out_of_range("round query");
        std::optional<Word> force;
        if ((i==3 || i==5) && !visible[i].count(x)) {
            auto result=graph.solve({i,x},visible);
            if (!result.consistent) ++inconsistent_components;
            else force=result.forced;
        }
        Word y=base.query(i,x,force);
        if (force) {
            forced+=y==*force;
            prior_conflicts+=y!=*force;
        }
        if (visible[i].emplace(x,y).second) new_boundary(i,x,y);
        return y;
    }
    Sweep& state() {return base;}
    const Sweep& state() const {return base;}
    Index probes() const {return base.stats().probes+extra_probes;}
    const Counts& stats() const {return base.stats();}
    void check() const {
        base.verify_tasks();
        if (extra_probes!=visible[1].size()*visible[2].size())
            throw std::logic_error("boundary pair count");
    }
};
} // namespace deferred_boundary
