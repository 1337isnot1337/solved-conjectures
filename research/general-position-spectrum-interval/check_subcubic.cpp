// Finite part of the subcubic triangle-free proof. Compile as C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int limit = 20;
using Mask = std::uint32_t;
using Rows = std::array<Mask,limit>;
using Order = std::array<int,limit>;
using Edges = std::vector<std::pair<int,int>>;
using Subsets = std::array<std::vector<Mask>,limit+1>;

Mask bit(int i) { return Mask{1} << i; }
int first(Mask s) { return std::countr_zero(s); }

void add(Rows& r, int i, int j) {
    if (i == j || (r[i] & bit(j))) throw std::runtime_error("invalid edge");
    r[i] |= bit(j);
    r[j] |= bit(i);
}

void remove(Rows& r, int i, int j) {
    r[i] &= ~bit(j);
    r[j] &= ~bit(i);
}

struct Search {
    int h;
    Rows graph{}, forbidden{};
    Subsets without_leaf, no_triples;
    std::uint64_t nodes = 0, tested = 0, reordered = 0, twice = 0;

    explicit Search(int h) : h(h) {
        for (int i = 1; i < h; ++i) add(graph,i-1,i);
        for (Mask s = 1; s < bit(h); ++s) {
            int size = std::popcount(s);
            if (!(s & 1)) without_leaf[size].push_back(s);
            if (!(s & (s >> 1) & (s >> 2))) no_triples[size].push_back(s);
        }
    }

    Mask neighbours(Mask s) const {
        Mask out = 0;
        for (; s; s &= s-1) out |= graph[first(s)];
        return out;
    }

    bool bipartite(Mask s) const {
        while (s) {
            Mask layer = s & -s;
            while (layer) {
                Mask next = neighbours(layer);
                if (next & layer) return false;
                s &= ~layer;
                layer = next & s;
            }
        }
        return true;
    }

    bool has_bipartite_set_without_leaf(int k) const {
        for (Mask s : without_leaf[k])
            if (bipartite(s)) return true;
        return false;
    }

    // A forward orientation of s is transitive precisely when no selected
    // vertex has selected neighbours both earlier and later in the order.
    bool some_transitive(const std::vector<Mask>& sets, const Order& order) const {
        Rows before{};
        Mask seen = 0;
        for (int i = 0; i < h; ++i) {
            before[order[i]] = seen;
            seen |= bit(order[i]);
        }
        for (Mask s : sets) {
            bool ok = true;
            for (Mask r = s; r; r &= r-1) {
                int v = first(r);
                Mask adj = graph[v] & s;
                if ((adj & before[v]) && (adj & ~before[v])) {
                    ok = false;
                    break;
                }
            }
            if (ok) return true;
        }
        return false;
    }

    bool changed_order(Order& order, const std::vector<Mask>& sets, int moves) const {
        if (!moves) return !some_transitive(sets,order);
        for (int i = 0; i < h; ++i)
            for (int j = i+1; j < h; ++j) {
                std::swap(order[i],order[j]);
                bool success = changed_order(order,sets,moves-1);
                std::swap(order[i],order[j]);
                if (success) return true;
            }
        return false;
    }

    void test() {
        ++tested;
        Order order;
        std::iota(order.begin(),order.end(),0);
        int k = (2*h+2)/3;
        while (k >= 8 && !some_transitive(no_triples[k],order)) --k;
        if (k < 8 || has_bipartite_set_without_leaf(k+1)) return;

        // The capacity minus one is the capacity after deleting the leaf.
        while (k >= 8 && !has_bipartite_set_without_leaf(k)) --k;
        if (k < 8) return;
        ++reordered;
        std::vector<Mask> sets;
        for (Mask s = 1; s < bit(h); ++s)
            if (std::popcount(s) == k && bipartite(s)) sets.push_back(s);
        if (changed_order(order,sets,1)) return;
        ++twice;
        if (!changed_order(order,sets,2)) throw std::runtime_error("order test failed");
    }

    struct Triple { Mask body, block; };

    // Any completion at distance at most two must include one listed edge.
    static Edges options(Triple a, Triple b, const Rows& can, Mask two_slots) {
        Edges result;
        for (Mask p = a.body; p; p &= p-1)
            for (Mask q = can[first(p)] & b.block; q; q &= q-1)
                result.emplace_back(first(p),first(q));
        for (Mask p = b.body; p; p &= p-1)
            for (Mask q = can[first(p)] & a.block & ~a.body; q; q &= q-1)
                result.emplace_back(first(p),first(q));
        // If both edges to a common neighbour are missing, require just
        // the first edge to it. The next search node can force the other.
        for (Mask w = two_slots & ~(a.block | b.block); w; w &= w-1) {
            int v = first(w);
            if (can[v] & b.body)
                for (Mask p = can[v] & a.body; p; p &= p-1)
                    result.emplace_back(first(p),v);
        }
        return result;
    }

    void run() {
        ++nodes;
        Mask free = 0, two_slots = 0;
        for (int i = 0; i < h; ++i) {
            int bound = i == 0 ? 1 : 3;
            int slots = bound - std::popcount(graph[i]);
            if (slots < 0) throw std::runtime_error("degree bound exceeded");
            if (slots > 0) free |= bit(i);
            if (slots > 1) two_slots |= bit(i);
        }
        Rows can{};
        for (Mask r = free; r; r &= r-1) {
            int i = first(r);
            can[i] = free & ~(bit(i) | graph[i] | neighbours(graph[i]) | forbidden[i]);
        }
        std::vector<Triple> triples;
        Edges choices;
        for (int i = 0; i < h; ++i)
            for (Mask p = graph[i]; p; p &= p-1)
                for (Mask q = p & (p-1); q; q &= q-1) {
                    Mask body = bit(i) | bit(first(p)) | bit(first(q));
                    Triple t{body,body | neighbours(body)};
                    for (Triple old : triples) {
                        if (old.block & t.block) continue;
                        Edges trial = options(old,t,can,two_slots);
                        if (trial.empty()) return;
                        if (choices.empty() || trial.size() < choices.size())
                            choices = std::move(trial);
                    }
                    triples.push_back(t);
                }
        if (choices.empty()) {
            // This graph has no separated pair. Its strict supersets may
            // also matter, so branch over every possible additional edge.
            test();
            for (int i = 0; i < h; ++i)
                for (Mask q = can[i] & ~(bit(i+1)-1); q; q &= q-1)
                    choices.emplace_back(i,first(q));
        }
        // Partition completions by the first listed edge that they contain.
        for (auto [i,j] : choices) {
            add(graph,i,j);
            run();
            remove(graph,i,j);
            add(forbidden,i,j);
        }
        for (auto [i,j] : choices) remove(forbidden,i,j);
    }
};
} // namespace

int main() {
    std::cout << "path nodes tested reordered twice\n";
    for (int size = 12; size <= limit; ++size) {
        Search task(size);
        task.run();
        std::cout << task.h << ' ' << task.nodes << ' '
                  << task.tested << ' ' << task.reordered << ' ' << task.twice << '\n';
    }
}
