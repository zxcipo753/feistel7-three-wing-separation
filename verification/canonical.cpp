// Check a lower-bound cylinder on predetermined real table assignments.
// This is a conditioned replay. It has no mode accepting an external oracle.
#include "instrumented/three_wing.hpp"
#include "workload.hpp"
#include <iostream>

namespace {
using namespace three_wing;
using cylinder::Path;
using cylinder::Guide;

class Completion final : public PermutationPort {
    unsigned n;
    std::mt19937_64 rng;
    Remaining domain,range;
    std::map<Block,Block> direct,inverse;
    Index pack(Block x) const {return (Index(x.first)<<n)|x.second;}
    Block unpack(Index x) const {return {Word(x>>n),Word(x)&mask_for(n)};}
public:
    Completion(unsigned bits,Index seed):n(bits),rng(seed),domain(Index(1)<<(2*n)),range(Index(1)<<(2*n)) {}
    void put(Block a,Block b) {
        auto [it,added]=direct.emplace(a,b);
        if (!added) {if (it->second!=b) throw std::logic_error("inconsistent prescribed image");return;}
        if (!inverse.emplace(b,a).second) throw std::logic_error("non-injective record");
        domain.erase(pack(a));range.erase(pack(b));
    }
    Block forward(Block a) override {
        auto it=direct.find(a); if (it!=direct.end()) return it->second;
        Block b=unpack(range.choose(rng));put(a,b);return b;
    }
    Block backward(Block b) override {
        auto it=inverse.find(b); if (it!=inverse.end()) return it->second;
        Block a=unpack(domain.choose(rng));put(a,b);return a;
    }
};

struct Diagram {
    Guide g;
    std::array<Path,3> paths{};
    std::mt19937_64 coins;
    Word mask;
    Diagram(unsigned n,Index seed):coins(seed),mask(mask_for(n)) {
        auto cell=[&](int i,Word x) {
            auto [it,fresh]=g.values[i].emplace(x,0);
            if (fresh) it->second=Word(coins())&mask;
            return it->second;
        };
        // Fixed equalities between three rows of the complete real graph.
        for (int row=0;row<3;++row) {
            Path& w=paths[row];
            if (row<2) {
                w[2]=Word(row); w[3]=0;
                for (int i=3;i<=5;++i) w[i+1]=w[i-1]^cell(i,w[i]);
            } else {
                w[5]=paths[0][5]; w[6]=paths[0][6]^1u;
                for (int i=5;i>=3;--i) w[i-1]=w[i+1]^cell(i,w[i]);
            }
            for (int i=2;i>=1;--i) w[i-1]=w[i+1]^cell(i,w[i]);
            for (int i=6;i<=7;++i) w[i+1]=w[i-1]^cell(i,w[i]);
            g.paths.emplace(Block{w[0],w[1]},w);
        }
    }
    bool regular() const {
        if (paths[0][5]==paths[1][5]) return false;
        for (int i:{1,2,6,7}) if (g.values[i].size()!=3) return false;
        return true;
    }
};

bool avoid_extra(const Diagram& data,Completion& pi) {
    const auto& t=data.g.values;
    std::set<Block> inputs,outputs,left,right;
    for (const auto& p:data.paths) {inputs.emplace(p[0],p[1]);outputs.emplace(p[7],p[8]);}
    for (auto [s,y]:t[1]) for (auto [l,unused]:t[2]) {
        Block a{l^y,s}; if (!inputs.count(a)) left.insert(a);
    }
    for (auto [u,y]:t[7]) for (auto [d,unused]:t[6]) {
        Block b{u,d^y}; if (!outputs.count(b)) right.insert(b);
    }
    if (left.size()!=6 || right.size()!=6) throw std::logic_error("cross-collar count");
    bool ok=true;
    for (auto a:left) ok &= t[7].count(pi.forward(a).first)==0;
    for (auto b:right) ok &= t[1].count(pi.backward(b).second)==0;
    return ok;
}

void replay(Diagram& data,Completion& pi,unsigned n,Index seed,bool delayed_inner,bool reference) {
    auto& guide=data.g;
    guide.raw_draws=0;guide.branches.clear();
    cylinder::current=&guide;
    inspected::ThreeWingRepair sim(n,pi,mix(seed^3),mix(seed^4),
                delayed_inner?Policy::after_source:Policy::immediate,reference,true,false,delayed_inner);
    // The addresses and expected words below all come from the fixed table diagram.
    for (int row=0;row<3;++row) {
        const auto& path=data.paths[row];
        auto order=row<2?std::array<int,4>{2,1,7,6}:std::array<int,4>{6,7,1,2};
        for (int i:order) {
            auto got=sim.query(i,path[i]);
            if (got!=(path[i-1]^path[i+1])) throw std::logic_error("missed table cylinder");
        }
    }
    sim.check();
    Word N=1u<<n;
    if (guide.raw_draws!=9 || sim.metrics().certified!=3 || guide.branches.size()!=3)
        throw std::logic_error("wrong number of footprint entries");
    std::array<cylinder::Branch,3> expected{{{Mass(N)*N,1},{N-1,1},{N,N}}};
    for (unsigned i=0;i<3;++i) if (guide.branches[i].total!=expected[i].total ||
                        guide.branches[i].weight!=expected[i].weight) throw std::logic_error("row mass");
    cylinder::current=nullptr;
}
}

int main() {
    using namespace three_wing;
    try {
        std::cout<<"bits,real_draws,regular,clean_extensions,eager_replays,before_inner_replays\n";
        for (unsigned n:{4,6,8,10,12,14,16}) {
            unsigned regular=0,clean=0;
            constexpr unsigned trials=20000;
            for (unsigned k=0;k<trials;++k) {
                Index seed=mix((Index(n)<<48)^Index(8400000+k));
                Diagram diagram(n,mix(seed^1));
                if (!diagram.regular()) continue;
                ++regular;
                Completion pi(n,mix(seed^2));
                for (const auto& p:diagram.paths) pi.put({p[0],p[1]},{p[7],p[8]});
                if (!avoid_extra(diagram,pi)) continue;
                ++clean;
                for (bool early:{false,true}) for (bool ref:{false,true}) replay(diagram,pi,n,seed,early,ref);
            }
            std::cout<<n<<','<<trials<<','<<regular<<','<<clean<<','<<clean<<','<<clean<<'\n';
        }
    } catch (const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
