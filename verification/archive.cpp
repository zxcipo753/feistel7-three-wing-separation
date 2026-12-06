#include "baseline/boundary_repair.hpp"
#include "workload.hpp"
#include "merge_view.hpp"
#include "instrumented/three_wing.hpp"
#include "front_fixture.hpp"
#include <fstream>
#include <iostream>
#include <sstream>

namespace {
using namespace three_wing;
struct Score {bool valid=true,first=true,joint=true;};

template<class Play>
Score reproduce(int n,Index seed,LazyPermutation& pi,Play fixture,std::ostream* details,bool revised) {
    boundary::BoundaryRepair old(n,pi,mix(seed^4));
    auto perm=[&](Block key,bool inverse) {
        Block value=inverse?pi.backward(key):pi.forward(key);
        if (trace_log::stream) {
            ++trace_log::call;
            trace_log::event("P",inverse,key.first,key.second,value.first,value.second);
        }
        return value;
    };
    fixture([&](int i,Word x){return old.query(i,x);},perm);
    for (auto v:variants) {
        if (v.private_target && v.timing==Policy::after_source) {
            ThreeWingRepair original(n,pi,mix(seed^4),mix(seed^77),v.timing,false,true);
            inspected::ThreeWingRepair audit(n,pi,mix(seed^4),mix(seed^77),v.timing,true,true,true);
            trace_log::call=0;
            trace_log::stream=revised?nullptr:details;
            auto result=fixture([&](int i,Word x) {
                ++trace_log::call;
                trace_log::event("F",i,x);
                Word y=original.query(i,x);
                if (audit.query(i,x)!=y) throw std::logic_error("archived answer disagrees with independent detector");
                trace_log::event("answer",i,x,y,audit.last_public_law(),audit.last_public_width(),
                                 audit.stats().unresolved,audit.metrics().impossible);
                return y;
            },perm);
            original.check(); audit.check();
            if (original.metrics().impossible!=audit.metrics().impossible ||
                original.stats().unresolved!=audit.stats().unresolved) throw std::logic_error("archive counters");
            trace_log::stream=nullptr;
            if (!revised) return result;
            inspected::ThreeWingRepair sim(n,pi,mix(seed^4),mix(seed^77),v.timing,false,true,false,true),
                                      ref(n,pi,mix(seed^4),mix(seed^77),v.timing,true,true,false,true);
            auto checked=fixture([&](int i,Word x){
                Word y=sim.query(i,x);
                if (ref.query(i,x)!=y) throw std::logic_error("revised branch disagrees");
                return y;
            },perm);
            sim.check(); ref.check();
            return checked;
        }
        ThreeWingRepair s(n,pi,mix(seed^4),mix(seed^77),v.timing,false,v.private_target);
        fixture([&](int i,Word x){return s.query(i,x);},perm);
    }
    throw std::logic_error("selected policy missing");
}

Score replay(const std::string& family,const std::string& order,int t,std::ostream* out,bool revised) {
    if (family=="merge") {
        constexpr int n=12;
        Index seed=mix((Index(n)<<48)^Index(2100000+t));
        LazyPermutation pi(n,mix(seed^1));
        return reproduce(n,seed,pi,[&](auto ask,auto perm) {
            auto r=mergeview::checked(ask,[&](Block x){return perm(x,false);},order);
            return Score{r.shifted,r.three,r.four};
        },out,revised);
    }
    constexpr int n=10;
    bool inverse=order=="inverse";
    Index seed=mix((Index(n)<<48)^(Index(inverse)<<32)^Index(3200000+t));
    Word mask=mask_for(n);
    Block start{Word(mix(seed^8))&mask,Word(mix(seed^9))&mask};
    LazyPermutation pi(n,mix(seed^1));
    Block other=inverse?pi.backward(start):pi.forward(start);
    if (out) *out<<"0\tP\t"<<inverse<<'\t'<<start.first<<'\t'<<start.second<<'\t'<<other.first<<'\t'<<other.second<<'\n';
    auto fixture=[&](auto ask,auto) {
        archivedfront::preset(ask,mask,mix(seed^81));
        auto score=archivedfront::trace_record(inverse?other:start,inverse?start:other,
                                                archivedfront::placement(1,inverse),ask);
        return Score{true,score.first_check,score.first_check && score.second_check};
    };
    return reproduce(n,seed,pi,fixture,out,revised);
}
}

int main(int argc,char** argv) {
    try {
        bool revised=argc==2 && std::string(argv[1])=="inner";
        if (!(argc==1 || revised)) throw std::invalid_argument("optional argument is inner");
        std::string prefix=revised?"results/before-inner-":"results/";
        std::ofstream totals(prefix+"archive.csv"),cases(prefix+"cases.csv");
        totals<<"family,order,trials,eligible,first_failed,joint_failed\n";
        cases<<"family,order,trial,first_failed,joint_failed\n";
        for (auto [family,order,limit]:std::vector<std::tuple<std::string,std::string,int>>{
                {"merge","centre",5000},{"merge","rowwise",5000},{"merge","preleft",5000},
                {"occupied","forward",10000},{"occupied","inverse",10000}}) {
            int eligible=0,first=0,joint=0;
            for (int t=0;t<limit;++t) {
                auto r=replay(family,order,t,nullptr,revised);
                eligible+=r.valid; first+=r.valid && !r.first; joint+=r.valid && !r.joint;
                if (r.valid && !r.joint) {
                    int id=(family=="merge"?2100000:3200000)+t;
                    cases<<family<<','<<order<<','<<id<<','<<!r.first<<','<<!r.joint<<'\n';
                    if (revised) continue;
                    std::ofstream trace("results/"+family+"-"+std::to_string(id)+".tsv");
                    auto again=replay(family,order,t,&trace,revised);
                    if (r.first!=again.first || r.joint!=again.joint) throw std::logic_error("replay drift");
                }
            }
            totals<<family<<','<<order<<','<<limit<<','<<eligible<<','<<first<<','<<joint<<'\n';
        }
    } catch (const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
