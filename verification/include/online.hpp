#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace feistel {
using Word = std::uint32_t;
using Index = std::uint64_t;
using Block = std::pair<Word, Word>;
using Table = std::map<Word, Word>;
using Key = std::pair<int, Word>;

struct PermutationPort {
    virtual Block forward(Block input) = 0;
    virtual Block backward(Block output) = 0;
    virtual ~PermutationPort() = default;
};

// Sparse swap-and-delete array and its inverse, initially the identity.
class Remaining {
    Index count;
    std::map<Index, Index> at, position;
    static Index get(const std::map<Index, Index>& m, Index x) {
        auto it = m.find(x);
        return it == m.end() ? x : it->second;
    }
public:
    explicit Remaining(Index size) : count(size) {}
    Index choose(std::mt19937_64& rng) const {
        if (!count) throw std::logic_error("empty pool");
        return get(at, std::uniform_int_distribution<Index>(0, count - 1)(rng));
    }
    void erase(Index value) {
        Index index = get(position, value);
        if (!count || index >= count || get(at, index) != value)
            throw std::logic_error("invalid pool removal");
        Index last_index = --count;
        Index last_value = get(at, last_index);
        at.erase(last_index);
        position.erase(value);
        if (index != last_index) {
            at[index] = last_value;
            position[last_value] = index;
        }
    }
};

inline Word mask_for(int bits) {
    if (bits < 1 || bits > 30) throw std::invalid_argument("half-width must be 1..30");
    return (Word(1) << bits) - 1;
}

class LazyPermutation final : public PermutationPort {
    int bits;
    Word mask;
    std::mt19937_64 rng;
    std::map<Index, Index> fwd, rev;
    Remaining domain, range;
    Index pack(Block p) const {
        if (p.first > mask || p.second > mask) throw std::out_of_range("block");
        return (Index(p.first) << bits) | p.second;
    }
    Block unpack(Index x) const { return {Word(x >> bits), Word(x & mask)}; }
    void install(Index x, Index y) {
        domain.erase(x);
        range.erase(y);
        fwd.emplace(x, y);
        rev.emplace(y, x);
    }
public:
    LazyPermutation(int n, Index seed) : bits(n), mask(mask_for(n)), rng(seed),
        domain(Index(1) << (2 * n)), range(Index(1) << (2 * n)) {}
    Block forward(Block p) override {
        Index x = pack(p);
        auto it = fwd.find(x);
        if (it != fwd.end()) return unpack(it->second);
        Index y = range.choose(rng);
        install(x, y);
        return unpack(y);
    }
    Block backward(Block p) override {
        Index y = pack(p);
        auto it = rev.find(y);
        if (it != rev.end()) return unpack(it->second);
        Index x = domain.choose(rng);
        install(x, y);
        return unpack(x);
    }
};

struct Stats {
    Index calls = 0, tasks = 0, completions = 0, unresolved = 0, probes = 0, writes = 0;
};

struct Trigger { int j; Word a, b; };

class Simulator {
    int r;
    Word mask;
    PermutationPort& pi;
    std::mt19937_64 rng;
    bool expand, longest_first, middle_only;
    std::vector<int> zones;
    std::array<Table, 8> cells;
    std::array<std::set<Word>, 8> anchors;
    std::array<std::deque<Word>, 8> waiting;
    Stats totals;

    Word draw() { return Word(rng()) & mask; }

    void install(int i, Word x, Word y) {
        auto [pos, fresh] = cells[i].emplace(x, y);
        if (!fresh && pos->second != y) throw std::logic_error("immutable round cell");
        if (fresh) {
            ++totals.writes;
            if (expand) waiting[i].push_back(x);
        }
    }

    void admit(int i, Word x, std::vector<Trigger>& queue) {
        if (!anchors[i].insert(x).second) return;
        for (int j : zones) {
            if (j == i) for (Word b : anchors[j + 1]) queue.push_back({j, x, b});
            if (j + 1 == i) for (Word a : anchors[j]) queue.push_back({j, a, x});
        }
    }

    int known_length(Trigger t) const {
        Word a = t.a, b = t.b;
        int count = 0;
        for (int i = t.j; i >= 1; --i) {
            auto it = cells[i].find(a);
            if (it == cells[i].end()) break;
            Word prev = b ^ it->second;
            b = a; a = prev; ++count;
        }
        a = t.a; b = t.b;
        for (int i = t.j + 1; i <= r; ++i) {
            auto it = cells[i].find(b);
            if (it == cells[i].end()) break;
            Word next = a ^ it->second;
            a = b; b = next; ++count;
        }
        return count;
    }

    bool bridge(Trigger t, int k, std::map<Key, Word>& proposals) {
        // Every round outside k,k+1 is evaluated once in this attempt.
        // Failed attempts keep their permutation probes and discard pending writes.
        std::array<Word, 9> x{};
        std::map<Key, Word> pending;
        x[t.j] = t.a; x[t.j + 1] = t.b;
        auto value = [&](int i) {
            Key key{i, x[i]};
            auto old = cells[i].find(x[i]);
            if (old != cells[i].end()) return old->second;
            auto it = proposals.find(key);
            if (it == proposals.end()) it = proposals.emplace(key, draw()).first;
            pending.emplace(key, it->second);
            return it->second;
        };
        auto left = [&](int from, int to) {
            for (int i = from; i >= to; --i) x[i - 1] = x[i + 1] ^ value(i);
        };
        auto right = [&](int from, int to) {
            for (int i = from; i <= to; ++i) x[i + 1] = x[i - 1] ^ value(i);
        };
        ++totals.probes;
        if (k > t.j) {
            left(t.j, 1);
            std::tie(x[r], x[r + 1]) = pi.forward({x[0], x[1]});
            right(t.j + 1, k - 1);
            left(r, k + 2);
        } else {
            right(t.j + 1, r);
            std::tie(x[0], x[1]) = pi.backward({x[r], x[r + 1]});
            left(t.j, k + 2);
            right(1, k - 1);
        }
        for (int i : {k, k + 1}) {
            Word need = x[i - 1] ^ x[i + 1];
            auto old = cells[i].find(x[i]);
            if (old != cells[i].end() && old->second != need) return false;
            if (old == cells[i].end()) pending.emplace(Key{i, x[i]}, need);
        }
        for (const auto& [key, y] : pending) install(key.first, key.second, y);
#ifdef FEISTEL_AUDIT
        if (x[t.j] != t.a || x[t.j + 1] != t.b) throw std::logic_error("anchor changed");
        for (int i = 1; i <= r; ++i) {
            if (cells[i].at(x[i]) != (x[i - 1] ^ x[i + 1]))
                throw std::logic_error("committed path violates recurrence");
        }
#endif
        return true;
    }

    void complete(Trigger t) {
        ++totals.tasks;
        std::vector<int> gaps;
        for (int k = 1; k < r; ++k) if (k != t.j) gaps.push_back(k);
        // Prefer two rounds disjoint from the two admitted addresses, then the centre.
        auto priority = [&](int k) {
            return std::tuple{std::abs(k - t.j) == 1, std::abs(2 * k - r), k};
        };
        std::sort(gaps.begin(), gaps.end(), [&](int a, int b) { return priority(a) < priority(b); });
        std::map<Key, Word> proposals;
        for (int k : gaps) if (bridge(t, k, proposals)) {
            ++totals.completions;
            return;
        }
        ++totals.unresolved;
    }

    void sweep(int i, Word x) {
        std::vector<Trigger> queue;
        if (r == 6) {
            if (i == 3) for (const auto& [b, y] : cells[4]) queue.push_back({3, x, b});
            if (i == 4) for (const auto& [a, y] : cells[3]) queue.push_back({3, a, x});
        } else if (i == 3 || i == 5) {
            for (const auto& [b, f] : cells[4]) {
                Word other = x ^ f;
                if (i == 3 && cells[5].count(other)) queue.push_back({3, x, b});
                if (i == 5 && cells[3].count(other)) queue.push_back({3, other, b});
            }
        } else if (i == 4) {
            Word f = cells[4].at(x);
            if (cells[3].size() <= cells[5].size()) {
                for (const auto& [a, y] : cells[3]) if (cells[5].count(a ^ f)) queue.push_back({3, a, x});
            } else {
                for (const auto& [c, y] : cells[5]) if (cells[3].count(c ^ f)) queue.push_back({3, c ^ f, x});
            }
        }
        for (Trigger t : queue) {
            Word x2 = t.b ^ cells[3].at(t.a);
            Word x5 = t.a ^ cells[4].at(t.b);
            Word penultimate = r == 6 ? x5 : t.b ^ cells[5].at(x5);
            Word before = r == 6 ? t.b : x5;
            auto depth = [&](int inner, int outer, Word inner_addr, Word neighbour) {
                auto it = cells[inner].find(inner_addr);
                if (it == cells[inner].end()) return 0;
                return 1 + int(cells[outer].count(neighbour ^ it->second));
            };
            bool from_left = depth(2, 1, x2, t.a) >= depth(r - 1, r, penultimate, before);
            std::map<Key, Word> proposals;
            ++totals.tasks;
            if (bridge(t, from_left ? r - 1 : 1, proposals) ||
                bridge(t, from_left ? 1 : r - 1, proposals)) ++totals.completions;
            else ++totals.unresolved;
        }
    }

public:
    Simulator(int rounds, int bits, PermutationPort& port, Index seed, bool expanded,
              bool ordered, bool only_middle = false)
        : r(rounds), mask(mask_for(bits)), pi(port), rng(seed), expand(expanded),
          longest_first(ordered), middle_only(only_middle), zones(rounds == 6 ? std::vector<int>{1,3,5}
                                                   : std::vector<int>{1,3,4,6}) {
        if (r != 6 && r != 7) throw std::invalid_argument("round count");
    }
    const Stats& stats() const { return totals; }
#ifdef FEISTEL_AUDIT
    void audit_sweep() const {
        if (!middle_only) return;
        Index count = 0;
        for (const auto& [a, fa] : cells[3])
            for (const auto& [b, fb] : cells[4])
                count += (r == 6 || cells[5].count(a ^ fb));
        if (count != totals.tasks) throw std::logic_error("missed or duplicate middle task");
    }
#endif
    Word query(int i, Word x) {
        if (i < 1 || i > r || x > mask) throw std::out_of_range("primitive query");
        ++totals.calls;
        bool fresh = !cells[i].count(x);
        if (fresh) install(i, x, draw());
        if (middle_only) {
            if (fresh) sweep(i, x);
            return cells[i].at(x);
        }
        std::vector<Trigger> queue;
        admit(i, x, queue);
        if (expand) {
            for (int h = 1; h <= r; ++h) {
                auto& q = waiting[h];
                while (!q.empty() && anchors[h].count(q.front())) q.pop_front();
                if (q.empty()) continue;
                Word v = q.front(); q.pop_front();
                admit(h, v, queue);
            }
        }
        if (longest_first) {
            std::stable_sort(queue.begin(), queue.end(), [&](Trigger a, Trigger b) {
                return known_length(a) > known_length(b);
            });
        }
        for (auto task : queue) complete(task);
        return cells[i].at(x);
    }
};
} // namespace feistel
