#pragma once
#include "merge_cases.hpp"

namespace mergeview {
using namespace feistel;

// Reconstruct the reported merge statistics from the ordinary public reads.
// The verifier gets no handle to a simulator, a permutation, or its state.
template<class Round,class Permute>
fixedmerge::Check checked(Round round,Permute permute,const std::string& order) {
    std::array<Table,8> table;
    std::map<Block,Block> receipts;
    auto ask=[&](int i,Word x) {
        Word y=round(i,x);
        if (table.at(i).emplace(x,y).first->second!=y) throw std::logic_error("changed merge round");
        return y;
    };
    auto receipt=[&](Block key) {
        Block value=permute(key);
        if (receipts.emplace(key,value).first->second!=value) throw std::logic_error("changed merge receipt");
        return value;
    };
    auto result=fixedmerge::sample(ask,receipt,order,[](int){});
    Word t=table[4].at(0),v=table[4].at(1),delta=t^v;
    if (result.shifted!=(delta!=0)) throw std::logic_error("distinct center shifts");
    if (!delta) return result;

    using Path=std::array<Word,9>;
    auto reconstruct=[&](Word a,Word b) {
        Path path{};
        path[3]=a; path[4]=b;
        for (int i=3;i;--i) path[i-1]=path[i+1]^table[i].at(path[i]);
        for (int i=4;i<=7;++i) path[i+1]=path[i-1]^table[i].at(path[i]);
        return path;
    };
    const std::array<Path,4> paths{
        reconstruct(0,0),reconstruct(delta,0),reconstruct(0,1),reconstruct(delta,1)
    };
    auto image=[&](const Path& p){return receipts.at({p[0],p[1]});};
    auto agrees=[&](const Path& p){return image(p)==Block{p[7],p[8]};};
    const bool three=std::all_of(paths.begin(),paths.begin()+3,agrees);
    bool isolated=true;
    for (int i:{1,2,6,7}) {
        std::set<Word> words;
        for (int k=0;k<3;++k) {
            Word x=paths[k][i];
            if (i==1 || i==7) x=std::min(x,x^delta);
            words.insert(x);
        }
        isolated &= words.size()==3;
    }
    auto topology=[&](int depth) {
        std::array<std::set<Word>,8> domain;
        std::multiset<Block> graph,expected;
        for (int k=0;k<depth;++k) {
            for (int i:{1,2,6,7}) domain[i].insert(paths[k][i]);
            expected.emplace(paths[k][3],paths[k][5]);
        }
        std::size_t left_keys=0;
        for (const auto& [key,val]:receipts) {
            auto [x,s]=key; auto [u,z]=val;
            if (!domain[1].count(s)) continue;
            Word l=x^table[1].at(s);
            if (!domain[2].count(l)) continue;
            ++left_keys;
            if (!domain[7].count(u)) continue;
            Word d=z^table[7].at(u);
            if (!domain[6].count(d)) continue;
            Word a=s^table[2].at(l),c=u^table[6].at(d);
            if (a==0 || a==delta || c==t || c==v) graph.emplace(a,c);
        }
        if (left_keys!=domain[1].size()*domain[2].size())
            throw std::logic_error("missing retrospective source read");
        return graph==expected;
    };
    const bool four=three && agrees(paths[3]);
    bool reflected=image(paths[3])==Block{image(paths[0]).first,image(paths[0]).second^1u};
    if (result.three!=three || result.four!=four || result.isolated!=isolated ||
        result.both!=(three && isolated) || result.topology!=(topology(2) && topology(3)) ||
        result.reflected_pair!=reflected) throw std::logic_error("independent merge statistic");
    return result;
}
}
