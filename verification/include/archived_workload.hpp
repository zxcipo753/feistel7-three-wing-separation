#pragma once
#include "workload.hpp"
namespace grid_workload {
using namespace feistel;
template<class F,class P,class Observe>
static unsigned archived(int n,Index tape,bool interleaved,F round,P perm,Observe on_failure) {
    std::map<Block,Block> direct,reverse;
    std::array<Table,8> public_cells;
    std::array<Word,8> last{},value{};
    auto request=[&](Block x,bool inv) {
        Block y=perm(x,inv);
        direct.emplace(inv?y:x,inv?x:y);
        reverse.emplace(inv?x:y,inv?y:x);
        return y;
    };
    auto ask=[&](int i,Word x) {
        Word y=round(i,x);
        if (public_cells[i].emplace(x,y).first->second!=y) throw std::logic_error("changed public answer");
        last[i]=x; value[i]=y; return y;
    };
    unsigned mask=0;
    auto check_path=[&](Index j,bool inv,bool mismatch) {
        // Decode the request from the path's first public transition,
        // then independently evaluate its full recurrence in the public tables.
        Block start=inv?Block{last[7],last[6]^value[7]}:Block{last[2]^value[1],last[1]};
        Block p=start;
        for (int k=0;k<7;++k) {
            if (inv) p={p.second^public_cells[7-k].at(p.first),p.first};
            else p={p.second,p.first^public_cells[k+1].at(p.second)};
        }
        bool observed=p!=(inv?reverse.at(start):direct.at(start));
        if (observed!=mismatch) throw std::logic_error("independent public path test");
        mask|=unsigned(observed)<<(j-1);
        if (observed) {
            Block A=inv?reverse.at(start):start, B=direct.at(A);
            auto l=public_cells[1].find(A.second),r=public_cells[7].find(B.first);
            bool offered=l!=public_cells[1].end() && r!=public_cells[7].end() &&
                (public_cells[2].count(A.first^l->second) || public_cells[6].count(B.second^r->second));
            on_failure(A,j,offered);
        }
    };
    auto result=exercise(7,n,16,tape,ask,request,interleaved,check_path);
    if (result.mismatches!=Index(__builtin_popcount(mask))) throw std::logic_error("path count");
    return mask;
}

}
