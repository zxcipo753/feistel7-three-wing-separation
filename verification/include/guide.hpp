#pragma once
#include "row_law.hpp"

namespace cylinder {
using namespace three_wing;
using Path=std::array<Word,9>;
struct Branch {Mass total,weight;};
struct Guide {
    std::array<Table,8> values;
    std::map<Block,Path> paths;
    std::vector<Branch> branches;
    unsigned raw_draws=0;
};
inline Guide* current=nullptr;

inline Index index_in_complement(const FreeWords& f,Word x) {
    if (f.pin) {
        if (*f.pin!=x) throw std::logic_error("wrong prescribed wire");
        return 0;
    }
    Index skipped=0;
    for (const auto& [y,v]:f.used) if (y<x) ++skipped;
    return Index(x)-skipped;
}
inline std::optional<Mass> cylinder_rank(const Demand& e,const RowLaw& law) {
    const auto& p=current->paths.at(e.input);
    Block wanted{p[4],e.left?p[5]:p[3]};
    Mass start=0,weight=0;
    if (!law.free_b.used.count(wanted.first) && !law.free_c.used.count(wanted.second)) {
        start=Mass(index_in_complement(law.free_b,wanted.first))*law.free_c.count()+
              index_in_complement(law.free_c,wanted.second);
        weight=1;
    } else {
        start=Mass(law.free_b.count())*law.free_c.count();
        for (const auto& item:law.single) {
            if (item==wanted) {weight=law.N; break;}
            start+=law.N;
        }
        if (!weight) for (const auto& item:law.twice) {
            Mass span=Mass(law.N)*law.N;
            if (item==wanted) {weight=span; break;}
            start+=span;
        }
    }
    if (!weight || start+weight>law.total() || law.unrank(start)!=wanted ||
        law.unrank(start+weight-1)!=wanted || (start && law.unrank(start-1)==wanted) ||
        (start+weight<law.total() && law.unrank(start+weight)==wanted))
        throw std::logic_error("canonical rank cylinder");
    current->branches.push_back({law.total(),weight});
    return start;
}
}
