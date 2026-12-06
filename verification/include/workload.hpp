#pragma once
#include "online.hpp"
namespace feistel {

template<class F>
Block walk(int r, Block p, bool inverse, F&& f) {
    auto [a, b] = p;
    if (inverse) {
        for (int i = r; i >= 1; --i) { Word prev = b ^ f(i, a); b = a; a = prev; }
    } else {
        for (int i = 1; i <= r; ++i) { Word next = a ^ f(i, b); a = b; b = next; }
    }
    return {a, b};
}

struct Real {
    std::array<Table, 8> f;
    std::mt19937_64 rng;
    Word mask;
    int rounds;
    Real(int r, int n, Index seed) : rng(seed), mask(mask_for(n)), rounds(r) {}
    Word query(int i, Word x) {
        if (i < 1 || i > rounds || x > mask) throw std::out_of_range("primitive query");
        auto it = f[i].find(x);
        if (it == f[i].end()) it = f[i].emplace(x, Word(rng()) & mask).first;
        return it->second;
    }
    Block permute(Block p, bool inv) {
        if (p.first > mask || p.second > mask) throw std::out_of_range("block");
        return walk(rounds, p, inv, [&](int i, Word x){ return query(i, x); });
    }
};

struct Trial {
    Index mismatches = 0, paths = 0, hidden = 0;
    Index d3 = 0, d4 = 0;
};

struct NoPathObserver {
    void operator()(Index, bool, bool) const {}
};

template<class F, class P, class Observer = NoPathObserver>
Trial exercise(int r, int n, int width, Index seed, F f, P permute, bool interleaved, Observer observed = {}) {
    std::mt19937_64 rng(seed);
    const Word mask = mask_for(n);
    auto word = [&]{ return Word(rng()) & mask; };
    std::array<Table, 8> previous;
    auto ask = [&](int i, Word x) {
        Word y = f(i, x);
        if (y > mask) throw std::logic_error("response out of range");
        auto [it, inserted] = previous[i].emplace(x, y);
        if (!inserted && it->second != y) throw std::logic_error("inconsistent replay");
        return y;
    };
    Trial result;
    struct Record { Block start, expected; bool inverse; };
    std::vector<Record> records;
    Word last = interleaved ? word() : 0;
    for (int h = 0; h < width; ++h) {
        Block start{word(), word()};
        if (interleaved) {
            Word address = last ^ word();
            start.second = ask(3 + (h % 2), address);
        }
        bool inverse = (h % 2 != 0);
        Block expected = permute(start, inverse);
        if (permute(expected, !inverse) != start) throw std::logic_error("inverse consistency");
        result.hidden += 2;
        records.push_back({start, expected, inverse});
        if (interleaved) last = ask(3 + ((h + 1) % 2), expected.first);
    }
    for (int i : {3, 4}) {
        Word a = word();
        ask(i, a); ask(i, (a + 1) & mask);
    }
    std::shuffle(records.begin(), records.end(), rng);
    for (auto record : records) {
        int i = 1 + int(rng() % r);
        ask(i, word());
        Block got = walk(r, record.start, record.inverse, ask);
        ++result.paths;
        result.mismatches += (got != record.expected);
        observed(result.paths, record.inverse, got != record.expected);
    }
    for (int i : {3, 4}) {
        // Copy the lookup key since a repeat can admit additional internal anchors.
        Word x = previous[i].begin()->first;
        ask(i, x);
    }
    result.d3 = previous[3].size(); result.d4 = previous[4].size();
    return result;
}

inline Index mix(Index z) {
    z += 0x9e3779b97f4a7c15ULL;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

} // namespace feistel
