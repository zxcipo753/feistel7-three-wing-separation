#pragma once
// The caller opens this extra pass only on the first public read of a
// physically fresh opposite inner cell. Several pending rows can refer to it.
namespace timing {
template<class Demand>
bool serves_inner(const Demand& row,int round,unsigned address) {
    return round==row.inner_round() && address==row.d;
}
}
