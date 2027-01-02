// Compile with c++ -std=c++20 -O3 and run without arguments.
// Check the rank-five, ten-normal triangle-connected shore obstruction.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Point = std::array<int, 5>;
using Palette = std::vector<int>;
constexpr int order = 781;  // |PG(4,5)|

class Geometry {
public:
    std::vector<Point> points;
    std::array<std::bitset<order>, order> annihilators;
    std::array<int, 5> basis{};
    std::vector<std::array<int, 4>> secants;

    Geometry() : secants(order * order) {
        for (int lead = 0; lead < 5; ++lead) {
            int count = 1;
            for (int j = lead + 1; j < 5; ++j) count *= 5;
            for (int tail = 0; tail < count; ++tail) {
                Point v{};
                v[lead] = 1;
                int digits = tail;
                for (int j = 4; j > lead; --j) {
                    v[j] = digits % 5;
                    digits /= 5;
                }
                ids[code(v)] = static_cast<int>(points.size());
                if (tail == 0) basis[lead] = static_cast<int>(points.size());
                points.push_back(v);
            }
        }
        for (int a = 0; a < order; ++a) {
            for (int b = 0; b < order; ++b) {
                int dot = 0;
                for (int j = 0; j < 5; ++j) dot += points[a][j] * points[b][j];
                annihilators[a][b] = (dot % 5 == 0);
                if (a == b) continue;
                for (int c = 1; c < 5; ++c) {
                    Point v{};
                    for (int j = 0; j < 5; ++j) v[j] = (points[a][j] + c * points[b][j]) % 5;
                    secants[a * order + b][c - 1] = normalized(v);
                }
            }
        }
    }

    const std::array<int, 4>& through(int a, int b) const {
        return secants[a * order + b];  // omit the two endpoints
    }

    int normalized(Point v) const {
        constexpr int inverse[] = {0, 1, 3, 2, 4};
        auto first = std::find_if(v.begin(), v.end(), [](int x) { return x != 0; });
        if (first == v.end()) throw std::logic_error("zero projective vector");
        int scale = inverse[*first];
        for (int& x : v) x = x * scale % 5;
        return ids[code(v)];
    }

private:
    std::array<int, 3125> ids{};
    static int code(const Point& v) {
        int n = 0;
        for (int x : v) n = 5 * n + x;
        return n;
    }
};

// A rank-growth history has at most 3^4=81 projective covectors avoiding it.
// Normalize on the first point. Each new triangle permits three of the five
// choices for the new dual coordinate. A further constraint only lowers this.
struct Mask {
    std::uint64_t lo = 0, hi = 0;
    explicit operator bool() const { return lo || hi; }
    int count() const { return std::popcount(lo) + std::popcount(hi); }
    int first() const { return lo ? std::countr_zero(lo) : 64 + std::countr_zero(hi); }
    void set(int i) {
        if (i < 64) lo |= std::uint64_t{1} << i;
        else hi |= std::uint64_t{1} << (i - 64);
    }
    Mask operator&(Mask b) const { return {lo & b.lo, hi & b.hi}; }
    Mask minus(Mask b) const { return {lo & ~b.lo, hi & ~b.hi}; }
};

class AxisSearch {
public:
    AxisSearch(const Geometry& g, const Palette& combined, int shore_size) {
        std::bitset<order> occupied, eligible, avoid;
        avoid.set();
        for (int a : combined) {
            occupied.set(a);
            avoid &= ~g.annihilators[a];
        }
        for (int i = 0; i < shore_size; ++i)
            for (int j = 0; j < i; ++j)
                for (int a : g.through(combined[i], combined[j])) eligible.set(a);
        eligible &= ~occupied;

        std::vector<int> duals;
        for (int i = 0; i < order; ++i) if (avoid[i]) duals.push_back(i);
        if (duals.size() > 81) throw std::logic_error("dual mask bound exceeded");
        for (int h = 0; h < static_cast<int>(duals.size()); ++h) all_duals.set(h);
        for (int a = 0; a < order; ++a) {
            if (!eligible[a]) continue;
            int slot = static_cast<int>(hits.size());
            Mask hit;
            for (int h = 0; h < static_cast<int>(duals.size()); ++h) {
                if (g.annihilators[a][duals[h]]) {
                    hit.set(h);
                    through_dual[h].push_back(slot);
                }
            }
            max_hit = std::max(max_hit, hit.count());
            hits.push_back(hit);
            all_slots.push_back(slot);
        }
        excluded.resize(hits.size());
    }

    bool possible() { return choose(all_duals, all_duals, {}, 0); }

private:
    std::vector<Mask> hits;
    std::array<std::vector<int>, 81> through_dual;
    std::vector<int> all_slots;
    std::vector<bool> excluded;
    Mask all_duals;
    int max_hit = 0;

    bool choose(Mask uncovered, Mask common, const std::array<Mask, 5>& facets, int size) {
        // Common covectors annihilate every selected axis. Each facet mask
        // annihilates every selected axis except its own, where it is nonzero.
        const auto& choices = uncovered ? through_dual[uncovered.first()] : all_slots;
        std::vector<int> tried;
        for (int a : choices) {
            if (excluded[a]) continue;
            excluded[a] = true;
            tried.push_back(a);
            Mask hit = hits[a], left = uncovered.minus(hit);
            if (left.count() > (4 - size) * max_hit) continue;
            std::array<Mask, 5> next{};
            next[size] = common.minus(hit);
            if (!next[size]) continue;
            bool feasible = true;
            for (int i = 0; i < size; ++i) {
                next[i] = facets[i] & hit;
                if (!next[i]) { feasible = false; break; }
            }
            if (!feasible) continue;
            if (size == 4) return true;  // capacity test above forces left empty
            Mask next_common = common & hit;
            if (next_common && choose(left, next_common, next, size + 1)) return true;
        }
        for (int a : tried) excluded[a] = false;
        return false;
    }
};

class Histories {
public:
    std::set<Palette> connected_ten;
    std::vector<Palette> connected_nine;

    explicit Histories(const Geometry& g) : geometry(g) { extend({g.basis[0]}, 1, false); }

private:
    const Geometry& geometry;
    void extend(const Palette& seen, int rank, bool used_extra) {
        if (rank == 5) {
            if (used_extra) {
                Palette sorted = seen;
                std::sort(sorted.begin(), sorted.end());
                connected_ten.insert(sorted);
            } else {
                connected_nine.push_back(seen);
            }
        } else {
            int fresh = geometry.basis[rank];
            for (int pivot : seen) {
                Palette next = seen;
                next.push_back(fresh);
                next.push_back(geometry.through(pivot, fresh)[0]);  // pivot + fresh
                extend(next, rank + 1, used_extra);
            }
        }
        if (used_extra) return;
        // One rank-neutral addition introduces a new point on an old pair's
        // projective line. It may occur before any subsequent rank increase.
        std::bitset<order> candidates;
        for (std::size_t i = 0; i < seen.size(); ++i)
            for (std::size_t j = 0; j < i; ++j)
                for (int a : geometry.through(seen[i], seen[j])) candidates.set(a);
        for (int a : seen) candidates.reset(a);
        for (int a = 0; a < order; ++a) {
            if (!candidates[a]) continue;
            Palette next = seen;
            next.push_back(a);
            extend(next, rank, true);
        }
    }
};

void verify_eleven(const Geometry& g) {
    std::set<int> palette;
    auto add = [&](Point p) {
        if (std::find(p.begin(), p.end(), 0) != p.end()) throw std::logic_error("zero coordinate");
        palette.insert(g.normalized(p));
    };
    for (int u : {1, 2, 3}) for (int v : {1, 3}) add({1, u, v, 1, 1});
    add({1, 2, 2, 1, 1});
    add({2, 1, 1, 1, 1});
    add({2, 1, 1, 2, 1});
    add({3, 2, 2, 2, 2});
    add({3, 2, 2, 3, 2});
    if (palette.size() != 11) throw std::logic_error("repeated normal");

    std::bitset<order> blocked, secants;
    for (int a : palette) {
        blocked |= g.annihilators[a];
        for (int b : palette) {
            if (a != b) for (int c : g.through(a, b)) secants.set(c);
        }
    }
    for (int axis : g.basis) {
        if (!secants[axis]) throw std::logic_error("missing coordinate secant");
        blocked |= g.annihilators[axis];
    }
    if (!blocked.all()) throw std::logic_error("unblocked dual point");

    // Start from a single point. A triple meeting the reached set in just one
    // point already joins both of its other points to the same component.
    std::set<int> reached = {*palette.begin()};
    for (std::size_t old_size = 0; old_size != reached.size();) {
        old_size = reached.size();
        for (int a : palette) for (int b : palette) {
            if (!reached.contains(a) || a == b) continue;
            for (int c : g.through(a, b)) if (palette.contains(c)) {
                reached.insert(b);
                reached.insert(c);
            }
        }
    }
    if (reached != palette) throw std::logic_error("disconnected triangle graph");
    const Palette positive(palette.begin(), palette.end());
    if (!AxisSearch(g, positive, 11).possible()) throw std::logic_error("axis search missed positive control");
}

int main() {
    Geometry g;
    verify_eleven(g);
    std::cout << "Verified the eleven-normal triangle-connected example.\n";
    Histories histories(g);
    if (histories.connected_ten.size() != 11322 || histories.connected_nine.size() != 105)
        throw std::logic_error("unexpected number of normalized palettes");
    for (const Palette& p : histories.connected_ten)
        if (AxisSearch(g, p, 10).possible()) throw std::logic_error("ten-normal shore survives");
    std::cout << "Excluded all 11,322 normalized connected ten-normal palettes." << std::endl;

    int external_cases = 0;
    for (Palette p : histories.connected_nine) {
        std::bitset<order> old;
        for (int a : p) old.set(a);
        p.push_back(-1);
        for (int a = 0; a < order; ++a) {
            if (old[a]) continue;
            ++external_cases;
            p.back() = a;
            if (AxisSearch(g, p, 9).possible()) throw std::logic_error("external normal survives");
        }
    }
    if (external_cases != 81060) throw std::logic_error("incomplete external search");
    std::cout << "Excluded all 81,060 nine-normal shore plus external-normal cases.\n";
}
