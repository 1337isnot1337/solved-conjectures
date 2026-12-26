// Sufficient tests on the distinct marked triples of nine points.
// Only the search for minimal blockers uses the maximum-degree pivot.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using std::popcount;
using Family = std::bitset<84>;
using Mask = std::uint64_t;  // one bit per triple avoiding point 8
constexpr Mask all = (Mask{1} << 56) - 1;
#ifdef WILD_PROFILE_46
constexpr int limit = 46;
#else
constexpr int limit = 45;
#endif
int triple[84], indexOf[512];
Mask through[8], neighbors[56];
std::vector<Family> partitions, sevens;
struct Four { Family pairs, inside, even; };
std::vector<Four> fours;

void require(bool ok) {
    if (!ok) throw std::logic_error("completion check failed");
}

void prepare() {
    int n = 0;
    for (unsigned t = 0; t < 512; ++t) if (popcount(t) == 3) {
        indexOf[t] = n;
        triple[n] = t;
        if (t < 256)
            for (int i = 0; i < 8; ++i)
                if (t >> i & 1) through[i] |= Mask{1} << n;
        ++n;
    }
    require(n == 84 && triple[55] < 256 && triple[56] > 256);
    for (int i = 0; i < 84; ++i)
        for (int j = i+1; j < 84; ++j) if (!(triple[i] & triple[j])) {
            int k = indexOf[511 ^ triple[i] ^ triple[j]];
            if (j < k) partitions.push_back(Family{}.set(i).set(j).set(k));
        }
    for (unsigned s = 0; s < 512; ++s) {
        if (popcount(s) == 4) {
            Four f;
            for (int i = 0; i < 84; ++i) {
                int c = popcount(s & triple[i]);
                f.pairs[i] = c >= 2;
                f.inside[i] = c == 3;
                f.even[i] = c % 2 == 0;
            }
            fours.push_back(f);
        }
        if (popcount(s) == 7) {
            Family f;
            for (int i = 0; i < 84; ++i) f[i] = (s | triple[i]) == s;
            sevens.push_back(f);
        }
    }
    require(partitions.size() == 280 && fours.size() == 126 && sevens.size() == 36);
}

std::array<unsigned, 8> rows{};
int degree[8], pivot;
long long ordered, graphs, nodes, leaves;
std::array<int, limit+1> histogram{};
bool sharp[8];
bool edge(int i, int j) { return rows.at(i) >> j & 1; }

// Keep the lexicographically largest lower triangle among all relabellings
// preserving the nonincreasing degree sequence. Ties leave the same graph.
bool canonical(int i, std::array<int, 8> p) {
    if (i == 8) return true;
    for (int k = i; k < 8; ++k) if (degree[p[k]] == degree[i]) {
        int j = 0;
        while (j < i && edge(i,j) == edge(p[k],p[j])) ++j;
        if (j < i) {
            if (edge(p[k],p[j])) return false;
        } else {
            std::swap(p[i], p[k]);
            if (!canonical(i+1, p)) return false;
            std::swap(p[i], p[k]);
        }
    }
    return true;
}

void check(Mask chosen) {
    ++leaves;
    Family marks(chosen);
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < i; ++j)
            if (edge(i,j)) marks.set(indexOf[256 | (1 << i) | (1 << j)]);
    for (const auto &p : partitions) require((p & marks).any());
    int size = marks.count();
    int d = 0, q = 0, parity = 0, seven = 0;
    for (int v = 0; v < 9; ++v) {
        int count = 0;
        for (int i = 0; i < 84; ++i) count += marks[i] && (triple[i] >> v & 1);
        d = std::max(d, count);
    }
    require(size <= limit && d == pivot);
    ++histogram[size];
#if defined(WILD_PROFILE) || defined(WILD_PROFILE_46)
    std::cout << "leaf " << marks << '\n';
#endif
    if (size > 45) return;  // The following tests concern sizes through 45.
    for (const auto &f : fours) {
        int sum = (marks & f.pairs).count() + 2*(marks & f.inside).count();
        q = std::max(q, sum);
        parity = std::max<int>(parity, (marks & f.even).count());
    }
    for (const auto &s : sevens) seven = std::max<int>(seven, (marks & s).count());
    require(d == 28 || q >= (size == 45 ? 29 : 30));
    require(d >= 22 || q >= 35 || parity >= 31 || seven == 35);
    // See regroup.md. The only other possibility is the full 28-star.
    require(d == 28 || parity >= 30 || seven >= 24);
    sharp[0] |= (size == 45 && d < 28 && q == 29);
    sharp[1] |= (d == 22 && q < 35 && parity < 31 && seven < 35);
    sharp[2] |= (d < 22 && q == 35 && parity < 31 && seven < 35);
    sharp[3] |= (d < 22 && q < 35 && parity == 31 && seven < 35);
    sharp[4] |= (d < 22 && q < 35 && parity < 31 && seven == 35);
    sharp[5] |= (d == 28 && parity < 30 && seven < 24);
    sharp[6] |= (d < 28 && parity == 30 && seven < 24);
    sharp[7] |= (d < 28 && parity < 30 && seven == 24);
}

// Remaining requirements are edges of the induced graph on available nodes.
// Branch on a node of maximum residual degree. Prune by a greedy matching.
void cover(Mask available, Mask chosen, int left) {
    ++nodes;
    int maximum = 0, v = 0, matching = 0;
    Mask free = available;
    for (Mask r = available; r; r &= r-1) {
        int i = std::countr_zero(r);
        Mask neighborsLeft = neighbors[i] & available;
        if (popcount(neighborsLeft) > maximum) {
            maximum = popcount(neighborsLeft);
            v = i;
        }
        Mask mates = neighborsLeft & free;
        if ((free >> i & 1) && mates) {
            free ^= (Mask{1} << i) | (mates & -mates);
            ++matching;
        }
    }
    if (matching > left) return;
    for (int i = 0; i < 8; ++i)
        if (degree[i] + popcount(chosen & through[i]) > pivot) return;
    if (!maximum) return check(chosen);
    Mask bit = Mask{1} << v, adjacent = neighbors[v] & available;
    cover(available ^ bit, chosen | bit, left-1);
    if (maximum <= left)
        cover(available ^ (bit | adjacent), chosen | adjacent, left-maximum);
}

void solve() {
    ++ordered;
    if (!canonical(0, {0,1,2,3,4,5,6,7})) return;
    ++graphs;
    for (int i = 0; i < 56; ++i) {
        neighbors[i] = 0;
        for (int j = 0; j < 56; ++j) if (!(triple[i] & triple[j])) {
            unsigned p = 255 ^ triple[i] ^ triple[j];
            require(p != 0 && (p & (p-1)) != 0 && p < 256);
            if (!edge(std::countr_zero(p), std::countr_zero(p & (p-1))))
                neighbors[i] |= Mask{1} << j;
        }
    }
    cover(all, 0, std::min(limit, 3*pivot) - pivot);
}

// Choose edges to later vertices, recording both ends by symmetric difference.
void generate(int i, int edges, int previous) {
    if (i == 8) {
        if (edges >= 10) { pivot = edges; solve(); }
        return;
    }
    unsigned later = 256 - (2u << i);
    for (unsigned mask = later;; mask = (mask-1) & later) {
        degree[i] = popcount(rows[i]) + popcount(mask);
        if (degree[i] <= previous) {
            auto toggle = [&] {
                rows[i] ^= mask;
                for (int j = i+1; j < 8; ++j)
                    if (mask >> j & 1) rows[j] ^= 1u << i;
            };
            toggle();
            generate(i+1, edges + popcount(mask), degree[i]);
            toggle();
        }
        if (!mask) break;
    }
}
}  // namespace

int main() {
    prepare();
    generate(0, 0, 7);
    for (bool hit : sharp) require(hit);
    require(ordered == 568540 && graphs == 11508);
    if (limit == 45) require(nodes == 2183715 && leaves == 176849);
    else require(nodes == 3131046 && leaves == 327704 && histogram[46] == 150855);
    require(histogram[43] == 30046 && histogram[44] == 49797 && histogram[45] == 83732);
    std::cout << "degree-ordered graphs " << ordered << ", representatives " << graphs
              << ", search nodes " << nodes << ", leaves " << leaves << '\n';
    for (int i = 28; i <= limit; ++i) std::cout << i << ' ' << histogram[i] << '\n';
}
