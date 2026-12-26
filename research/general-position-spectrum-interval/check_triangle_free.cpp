// Exhaustion for the triangle-free suffix argument. Compile as C++20.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int limit = 11;
using Mask = std::uint32_t;
using Arcs = std::array<Mask,limit>;
using Table = std::array<Arcs,limit>;

Mask bit(int i) { return Mask{1} << i; }
int first(Mask s) { return std::countr_zero(s); }

std::array<std::vector<Mask>,limit+1> by_size;
std::uint64_t graphs = 0, tests = 0, games = 0, nodes = 0;

Mask neighbours(const Arcs& arcs, Mask s) {
    Mask result = 0;
    for (; s; s &= s-1) result |= arcs[first(s)];
    return result;
}

// Return a bipartition on the indicated vertices if one exists.
bool bipartite(const Arcs& graph, Mask s, Mask* part = nullptr) {
    Mask result = 0;
    while (s) {
        Mask layer = s & -s;
        bool even = true;
        while (layer) {
            if (even) result |= layer;
            even = !even;
            Mask next = neighbours(graph,layer);
            if (next & layer) return false;
            s &= ~layer;
            layer = next & s;
        }
    }
    if (part) *part = result;
    return true;
}

bool transitive_in_path_order(const Arcs& graph, Mask s) {
    for (Mask m = s; m; m &= m-1) {
        int v = first(m);
        Mask adj = graph[v] & s;
        if ((adj & (bit(v)-1)) && (adj >> (v+1))) return false;
    }
    return true;
}

// between[a][b] consists of internal vertices on shortest directed a-b paths.
// Zero in dist means either equality or unreachable.
Table intervals(const Arcs& arcs, int n) {
    Table dist{}, between{};
    for (int a = 0; a < n; ++a) {
        Mask layer = bit(a), seen = layer;
        for (int d = 1; layer; ++d) {
            layer = neighbours(arcs,layer) & ~seen;
            seen |= layer;
            for (Mask m = layer; m; m &= m-1) dist[a][first(m)] = d;
        }
    }
    for (int a = 0; a < n; ++a)
        for (int b = 0; b < n; ++b)
            if (dist[a][b] >= 2)
                for (int v = 0; v < n; ++v)
                    if (dist[a][v] && dist[v][b] &&
                        dist[a][v] + dist[v][b] == dist[a][b])
                        between[a][b] |= bit(v);
    return between;
}

bool general(const Table& between, Mask s) {
    for (Mask a = s; a; a &= a-1)
        for (Mask b = s; b; b &= b-1)
            if (between[first(a)][first(b)] & s) return false;
    return true;
}

struct Suffix {
    Arcs graph;
    int n, t;

    // Under a missing t, rule out a score above t in any extension of
    // this orientation across the cut. Each recursive call spends a move.
    bool excluded(const Arcs& arcs, int budget) const {
        ++nodes;
        Table between = intervals(arcs,n);
        Mask checked = 0, success = 0;
        for (Mask s : by_size[t-1]) {
            if (s >= bit(n)) break;
            if ((success & s) || !general(between,s)) continue;
            if (!budget) return false;
            for (Mask m = s & ~checked; m; m &= m-1) {
                int v = first(m);
                checked |= bit(v);
                if (!arcs[v]) continue;
                Arcs child = arcs;
                for (Mask k = arcs[v]; k; k &= k-1) child[first(k)] |= bit(v);
                child[v] = 0;
                if (excluded(child,budget-1)) {
                    success |= bit(v);
                    break;
                }
            }
            if (!(success & s)) return false;
        }
        return true;
    }

    bool solve() const {
        for (Mask s : by_size[t-1]) {
            if (s >= bit(n)) return true;
            if (!transitive_in_path_order(graph,s)) continue;
            // The order alone did not settle this case.
            ++games;
            return solve_by_moves();
        }
        return true;
    }

    bool solve_by_moves() const {
        for (Mask set : by_size[t]) {
            if (set >= bit(n)) break;
            Mask part;
            if (!bipartite(graph,set,&part)) continue;
            for (Mask sources : {part, set ^ part})
                for (bool into : {true,false}) {
                    Arcs arcs{};
                    for (int a = 0; a < n; ++a)
                        for (int b = a+1; b < n; ++b) {
                            if (!(graph[a] & bit(b))) continue;
                            bool forward = true;
                            if (set & bit(a)) {
                                if (set & bit(b)) forward = sources & bit(a);
                                else forward = !into;
                            } else if (set & bit(b)) {
                                forward = into;
                            }
                            if (forward) arcs[a] |= bit(b);
                            else arcs[b] |= bit(a);
                        }
                    if (excluded(arcs,3)) return true;
                }
        }
        return false;
    }
};

// Number the Hamilton vertices back to front. The new vertex must be
// adjacent to the old last label and its neighbourhood must be independent.
void extend(const Suffix& old) {
    int v = old.n;
    Mask last = bit(v-1);
    Mask allowed = (last-1) & ~old.graph[v-1];
    for (Mask extra = allowed;; extra = (extra-1) & allowed) {
        if (!(neighbours(old.graph,extra) & extra)) {
            ++graphs;
            Suffix h = old;
            ++h.n;
            h.graph[v] = last | extra;
            for (Mask m = h.graph[v]; m; m &= m-1) h.graph[first(m)] |= bit(v);

            // Any larger bipartite subset uses the new vertex.
            for (Mask s : by_size[old.t]) {
                if (s >= bit(v)) break;
                if (bipartite(h.graph,s | bit(v))) {
                    ++h.t;
                    break;
                }
            }
            if (h.t > old.t && h.t >= 6 && (2*h.n+2)/3 > h.t-2) {
                ++tests;
                if (!h.solve()) throw std::runtime_error("unresolved suffix");
            }
            if (h.n == limit) {
                if (h.t < 8) throw std::runtime_error("capacity below eight");
            } else if (h.t < 9) {
                extend(h);
            }
        }
        if (!extra) break;
    }
}
} // namespace

int main() {
    for (Mask s = 1; s < bit(limit); ++s) by_size[std::popcount(s)].push_back(s);
    extend(Suffix{{},1,1});
    std::cout << "Graphs " << graphs << ", order tests " << tests
              << ", sink games " << games << ", game nodes " << nodes << '\n';
}
