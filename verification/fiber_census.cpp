// Offline census of the complete graphs of all small three-round Feistel maps.
// Output is a histogram of finite partial permutations, with no oracle interface.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

template<unsigned N>
void census() {
    constexpr unsigned M=N*N;
    unsigned maps=1;
    for (unsigned i=0;i<N;++i) maps*=N;
    std::vector<std::array<unsigned,N>> words(maps);
    for (unsigned i=0;i<maps;++i) {
        unsigned code=i;
        for (auto& v:words[i]) {v=code%N; code/=N;}
    }
    std::array<uint64_t,M*M*M> three{};
    std::array<std::array<uint64_t,M*M>,2> two{};
    for (auto& f:words) for (auto& g:words) for (auto& h:words) {
        std::array<unsigned,M> graph{},inverse{};
        for (unsigned x=0;x<M;++x) {
            unsigned a=x%N,b=(x/N)^f[a],c=a^g[b],d=b^h[c];
            graph[x]=N*c+d;
            inverse[graph[x]]=x;
        }
        unsigned u=graph[0],v=graph[N];
        ++three[(u*M+v)*M+inverse[u^1u]];
        ++two[0][u*M+v];
        ++two[1][u*M+graph[1]];
    }
    for (unsigned u=0;u<M;++u) for (unsigned v=0;v<M;++v) {
        for (unsigned j=0;j<2;++j) if (two[j][u*M+v])
            std::cout<<N<<','<<(j?"different":"same")<<','<<u<<','<<v<<",-1,"<<two[j][u*M+v]<<'\n';
        for (unsigned x=0;x<M;++x) {
            auto c=three[(u*M+v)*M+x];
            if (c) std::cout<<N<<",three,"<<u<<','<<v<<','<<x<<','<<c<<'\n';
        }
    }
}
int main() {
    std::cout<<"N,profile,u,v,x,tables\n";
    census<2>(); census<4>();
}
