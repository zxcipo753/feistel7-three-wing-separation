#include "baseline/boundary_repair.hpp"
#include "archived_workload.hpp"
#include "instrumented/three_wing.hpp"
#include <fstream>
#include <iostream>

int main(int argc,char** argv) {
    using namespace three_wing;
    try {
        if (argc!=6) throw std::invalid_argument("bits first mode trials mask-output");
        unsigned n=std::stoul(argv[1]),first=std::stoul(argv[2]),count=std::stoul(argv[4]);
        const std::string mode=argv[3]; bool interleaved=mode=="interleaved";
        if (!interleaved && mode!="bulk") throw std::invalid_argument("unknown mode");
        std::ofstream masks(argv[5]);
        Index old_bad=0,new_bad=0,cleared=0,introduced=0,old_paths=0,new_paths=0,empty=0,cap=0,queries=0;
        for (unsigned j=0;j<count;++j) {
            Index seed=mix((Index(n)<<48)^(Index(7)<<32)^Index(first+j));
            LazyPermutation p(n,mix(seed^1));
            auto direct=[&](Block x,bool inv){return inv?p.backward(x):p.forward(x);};
            auto play=[&](auto ask,auto failure){return grid_workload::archived(n,mix(seed^3),interleaved,ask,direct,failure);};
            auto silent=[](Block,Index,bool){};
            boundary::BoundaryRepair stock(n,p,mix(seed^4));
            play([&](int i,Word x){return stock.query(i,x);},silent);
            unsigned old=0;
            for (auto v:variants) {
                ThreeWingRepair s(n,p,mix(seed^4),mix(seed^77),v.timing,false,v.private_target);
                old=play([&](int i,Word x){return s.query(i,x);},silent);
                if (v.private_target && v.timing==Policy::after_source) break;
            }
            inspected::ThreeWingRepair sim(n,p,mix(seed^4),mix(seed^77),Policy::after_source,false,true,false,true),
                                      ref(n,p,mix(seed^4),mix(seed^77),Policy::after_source,true,true,false,true);
            auto ask=[&](int i,Word x) {
                Word y=sim.query(i,x);
                if (y!=ref.query(i,x)) throw std::logic_error("independent row or detector result");
                return y;
            };
            unsigned now=play(ask,[&](Block key,Index,bool){
                if (sim.coverage(key)==4 || sim.coverage(key)!=ref.coverage(key))
                    throw std::logic_error("certified row or independent state");
            });
            sim.check();ref.check();
            if (sim.metrics().attempts!=ref.metrics().attempts || sim.metrics().impossible!=ref.metrics().impossible ||
                    sim.physical()!=ref.physical()) throw std::logic_error("independent counters");
            if (old || now) masks<<n<<','<<first<<','<<mode<<','<<first+j<<','<<old<<','<<now<<'\n';
            old_bad+=old!=0;new_bad+=now!=0;cleared+=old && !now;introduced+=!old && now;
            old_paths+=__builtin_popcount(old);new_paths+=__builtin_popcount(now);
            empty+=sim.metrics().impossible;cap+=sim.metrics().cap;queries=std::max(queries,sim.physical());
        }
        std::cout<<n<<','<<first<<','<<mode<<','<<count<<','<<old_bad<<','<<new_bad<<','<<cleared<<','
                 <<introduced<<','<<old_paths<<','<<new_paths<<','<<empty<<','<<cap<<','<<queries<<'\n';
    } catch (const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
