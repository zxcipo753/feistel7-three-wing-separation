// Conformance of the public exterior tables to their lazy-function specification.
#include "deferred/three_wing.hpp"
#include "workload.hpp"
#include <iostream>

int main() {
    using namespace three_wing;
    try {
        std::cout<<"bits,policy,seeds,round_calls,received_demands,completion_attempts\n";
        for (unsigned bits:{2,4,6,8,10,12,14,16}) for (auto policy:variants) {
            if (policy.timing==Policy::immediate) continue;
            Index eligible=0,attempts=0;
            for (unsigned k=0;k<256;++k) {
                Index seed=mix((Index(bits)<<48)^Index(9200000+k));
                const Word mask=mask_for(bits);
                LazyPermutation pi(bits,mix(seed^1));
                ThreeWingRepair sim(bits,pi,mix(seed^2),mix(seed^3),policy.timing,k%2,policy.private_target);
                std::mt19937_64 words(mix(seed^2)),schedule(mix(seed^4));
                std::array<Table,8> reference;
                auto read=[&](int i,Word x){
                    auto [slot,fresh]=reference[i].emplace(x,0);
                    if (fresh) slot->second=Word(words())&mask;
                    Word got=sim.query(i,x);
                    if (got!=slot->second) throw std::logic_error("exterior response differs from lazy law");
                    return got;
                };
                for (unsigned j=0;j<8;++j) {
                    Block a{Word(schedule())&mask,Word(schedule())&mask};
                    Block b=pi.forward(a);
                    Word l=a.first^read(1,a.second),d=b.second^read(7,b.first);
                    read(2,l);read(6,d);
                    for (int i:{7,2,1,6}) read(i,Word(schedule())&mask);
                }
                sim.check();eligible+=sim.metrics().eligible;attempts+=sim.metrics().attempts;
            }
            if (attempts || !eligible) throw std::logic_error("unexpected deferred eligibility");
            std::cout<<bits<<','<<policy.name<<",256,16384,"<<eligible<<','<<attempts<<'\n';
        }
    } catch (const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
