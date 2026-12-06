#pragma once
#include "online.hpp"
#include <optional>

namespace three_wing {
using namespace feistel;
using Mass = unsigned __int128;

struct Demand {
    Block input, output;
    bool left;
    Word l, a, d, u;
    int source_round() const { return left ? 3 : 5; }
    int destination_round() const { return left ? 5 : 3; }
    int inner_round() const { return left ? 6 : 2; }
};

struct FreeWords {
    Word N;
    const Table& used;
    std::optional<Word> pin;
    Index count() const {
        if (pin) return !used.count(*pin);
        return Index(N)-used.size();
    }
    Word unrank(Index k) const {
        if (k>=count()) throw std::out_of_range("free-word rank");
        if (pin) return *pin;
        for (const auto& [word,value]:used) {
            if (word>k) break;
            ++k;
        }
        return Word(k);
    }
    // Independent inversion by prefix counts, used by the reference implementation.
    Word reference_rank(Index k) const {
        if (pin) return *pin;
        Word lo=0, hi=N-1;
        while (lo<hi) {
            Word mid=lo+(hi-lo)/2;
            Index seen=0;
            for (const auto& entry:used) if (entry.first<=mid) ++seen;
            if (Index(mid)+1-seen>k) hi=mid;
            else lo=mid+1;
        }
        return lo;
    }
};

struct RowLaw {
    Word N;
    FreeWords free_b,free_c;
    std::vector<Block> single,twice;
    bool reference;

    RowLaw(Word size,const Demand& e,std::optional<Word> b,std::optional<Word> c,
           const Table& middle,const Table& target,bool independently=false)
        : N(size),free_b{size,middle,b},free_c{size,target,c},reference(independently) {
        auto feasible=[&](Word x,Word y){return (!b || x==*b) && (!c || y==*c);};
        if (reference) {
            // Form every graph edge from either fixed table, then test both equations.
            std::set<Block> candidates;
            for (const auto& [x,v]:middle) candidates.emplace(x,e.a^v);
            for (const auto& [y,v]:target) candidates.emplace(e.d^v,y);
            for (auto [x,y]:candidates) if (feasible(x,y)) {
                auto m=middle.find(x),t=target.find(y);
                if (m!=middle.end() && m->second!=(e.a^y)) continue;
                if (t!=target.end() && t->second!=(e.d^x)) continue;
                (m!=middle.end() && t!=target.end()?twice:single).emplace_back(x,y);
            }
        } else {
            for (const auto& [x,v]:middle) {
                Word y=e.a^v;
                if (!feasible(x,y)) continue;
                auto old=target.find(y);
                if (old==target.end()) single.emplace_back(x,y);
                else if (old->second==(e.d^x)) twice.emplace_back(x,y);
            }
            for (const auto& [y,v]:target) {
                Word x=e.d^v;
                if (feasible(x,y) && !middle.count(x)) single.emplace_back(x,y);
            }
            std::sort(single.begin(),single.end());
        }
    }
    Mass total() const {
        return Mass(free_b.count())*free_c.count()+Mass(N)*single.size()+Mass(N)*N*twice.size();
    }
    Block unrank(Mass rank) const {
        if (rank>=total()) throw std::out_of_range("row rank");
        const Index width=free_c.count();
        Mass plain=Mass(free_b.count())*width;
        if (rank<plain) {
            Index x=Index(rank/width),y=Index(rank%width);
            return reference?Block{free_b.reference_rank(x),free_c.reference_rank(y)}
                            :Block{free_b.unrank(x),free_c.unrank(y)};
        }
        rank-=plain;
        if (rank<Mass(N)*single.size()) return single.at(std::size_t(rank/N));
        rank-=Mass(N)*single.size();
        return twice.at(std::size_t(rank/(Mass(N)*N)));
    }
};

inline std::optional<Mass> row_rank(std::mt19937_64& rng,Mass total,unsigned cap) {
    if (!total) return {};
    if (total==1) return Mass(0);
    Mass power=1;
    while (power<total) power<<=1;
    for (unsigned j=0;j<cap;++j) {
        Mass raw=rng();
        if (power>(Mass(1)<<64)) raw|=Mass(rng())<<64;
        raw &= power-1;
        if (raw<total) return raw;
    }
    return {};
}
}
