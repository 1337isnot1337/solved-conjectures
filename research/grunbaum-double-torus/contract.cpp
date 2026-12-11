// g++ -std=c++20 -O3 -o contract contract.cpp
// Read simple triangle-free cubic graphs in short graph6, one per line.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Corners = __uint128_t;
constexpr int N = 40;

Mask bit(int i) { return Mask(1) << i; }
Corners corner(int i) { return Corners(1) << i; }

struct Graph {
    int n, m = 0;
    Mask adj[N]{}, incident[N]{};
    int degree[N]{}, nbr[N][4], id[N][N], x[60], y[60];

    void add(int a, int b) {
        assert(a != b && !(adj[a] & bit(b)) && m < 60);
        for (int v : {a,b}) {
            int w = a ^ b ^ v;
            assert(degree[v] < 4);
            nbr[v][degree[v]++] = w;
            adj[v] |= bit(w);
            incident[v] |= bit(m);
            id[v][w] = m;
        }
        x[m] = a;
        y[m++] = b;
    }

    int slot(int v, int w) const {
        for (int i = 0; i < degree[v]; ++i)
            if (nbr[v][i] == w) return i;
        std::abort();
    }

    // Call visit once per undirected induced cycle. Its minimum vertex
    // comes first. Stop a path as soon as it can close to its first vertex.
    template<class Visit> void cycles(int limit, Visit visit) const {
        int path[N];
        auto extend = [&](auto &&self, int k, Mask used, Mask blocked) -> void {
            int v = path[k-1];
            for (Mask a = adj[v] & ~(used | blocked); a; a &= a-1) {
                int w = std::countr_zero(a);
                path[k] = w;
                if (k > 1 && (adj[w] & bit(path[0]))) {
                    if (w > path[1]) visit(path, k+1, used | bit(w));
                } else if (k+1 < limit) {
                    self(self, k+1, used | bit(w), k == 1 ? blocked : blocked | adj[v]);
                }
            }
        };
        for (int i = 0; i < n; ++i) {
            path[0] = i;
            extend(extend, 1, bit(i), bit(i)-1);
        }
    }

    // The marked edge contracts to vertex n-2. Its four neighbors are
    // inserted in alternating order. Reversal gives the only other order.
    Graph contract(int e) const {
        Graph h;
        h.n = n-1;
        int u = x[e], v = y[e], rank[N], next = 0;
        for (int i = 0; i < n; ++i)
            if (i != u && i != v) rank[i] = next++;
        for (int i = 1; i <= 2; ++i)
            for (int a : {u,v}) {
                int b = u ^ v ^ a;
                int w = nbr[a][(slot(a,b)+i)%3];
                h.add(n-2, rank[w]);
            }
        for (int i = 0; i < m; ++i)
            if (!((incident[u] | incident[v]) & bit(i))) h.add(rank[x[i]], rank[y[i]]);
        return h;
    }

    // Replace two disjoint edges by a common subdivision vertex.
    Graph splice(int e, int f) const {
        Graph h;
        h.n = n+1;
        for (int v : {x[e], x[f], y[e], y[f]}) h.add(n, v);
        for (int i = 0; i < m; ++i)
            if (i != e && i != f) h.add(x[i], y[i]);
        return h;
    }
};

Graph read(const std::string &s) {
    Graph g;
    g.n = s.at(0)-63;
    assert(g.n >= 6 && g.n <= N && g.n%2 == 0);
    assert(s.size() == static_cast<std::size_t>(1 + (g.n*(g.n-1)/2 + 5)/6));
    for (int j = 1, k = 0; j < g.n; ++j)
        for (int i = 0; i < j; ++i, ++k)
            if ((s[1+k/6]-63) & (1 << (5-k%6))) g.add(i,j);
    for (int i = 0; i < g.n; ++i) assert(g.degree[i] == 3);
    for (int e = 0; e < g.m; ++e) assert(!(g.adj[g.x[e]] & g.adj[g.y[e]]));
    return g;
}

struct Short { Mask edges, cut; };

Mask screen(const Graph &g) {
    Mask candidates = bit(g.m)-1;
    std::vector<Short> cycles;
    g.cycles(5, [&](int *p, int k, Mask) {
        if (!candidates) return;
        Mask edges = 0, touched = 0;
        for (int i = 0; i < k; ++i) {
            touched |= g.incident[p[i]];
            edges |= bit(g.id[p[i]][p[(i+1)%k]]);
        }
        Mask cut = touched ^ edges;
        for (auto other : cycles) {
            Mask common = edges & other.edges;
            int overlap = std::popcount(common);
            if (overlap >= 2)
                candidates &= cut | other.cut | (overlap == 2 ? common : 0);
        }
        cycles.push_back({edges, cut});
    });
    return candidates;
}

struct Face {
    Mask vertices, edges, signs;
    Corners corners;
};

struct Search {
    int n, target, selected[N];
    std::vector<Face> faces;
    std::vector<int> through[3*N+1];

    void record(const Graph &h, int *p, int k, Mask vertices) {
        Face f{vertices,0,0,0};
        for (int j = 0; j < k; ++j) {
            int v = p[j], w = p[(j+1)%k];
            int a = h.slot(v,p[(j+k-1)%k]), b = h.slot(v,w), d = h.degree[v];
            if ((a+1)%d == b) f.signs |= bit(v);
            else if ((b+1)%d != a) return;
            // Index each corner by the start slot of its forward step.
            int start = (a+1)%d == b ? a : b;
            f.corners |= corner(3*v+start);
            f.edges |= bit(h.id[v][w]);
        }
        int id = faces.size();
        faces.push_back(f);
        for (int i = 0; i < 3*n+1; ++i)
            if (f.corners & corner(i)) through[i].push_back(id);
    }

    bool extend(int count, Corners need, Mask fixed, Mask signs) {
        if (!need || count == target) return !need && count == target;
        int best = -1;
        for (int i = 0; i < 3*n+1; ++i) {
            int v = std::min(n-1,i/3);
            if ((fixed & bit(v)) && (need & corner(i))
                && (best < 0 || through[i].size() < through[best].size())) best = i;
        }
        assert(best >= 0);
        for (int id : through[best]) {
            const auto &f = faces[id];
            if ((f.corners & need) != f.corners) continue;
            Mask common = fixed & f.vertices;
            Mask reverse = (signs ^ f.signs) & common;
            if (reverse && reverse != common) continue;
            bool valid = true;
            for (int j = 0; j < count; ++j)
                if (std::popcount(f.edges & faces[selected[j]].edges) > 1) {
                    valid = false;
                    break;
                }
            if (!valid) continue;
            selected[count] = id;
            Mask next = reverse ? f.signs ^ f.vertices : f.signs;
            if (extend(count+1, need ^ f.corners, fixed | f.vertices, signs | next)) return true;
        }
        return false;
    }

    bool fits(const Graph &h) {
        n = h.n;
        target = h.m-n;
        faces.clear();
        for (auto &v : through) v.clear();
        h.cycles(target-1, [&](int *p, int k, Mask m) { record(h,p,k,m); });
        for (int i = 0; i < 3*n+1; ++i) if (through[i].empty()) return false;
        return extend(0, corner(3*n+1)-1, bit(n-1), bit(n-1));
    }
};

int main(int argc, char **argv) {
    bool full = argc == 2 && std::string(argv[1]) == "--no-screen";
    bool auxiliary = argc == 2 && std::string(argv[1]) == "--aux";
    assert(argc == 1 || full || auxiliary);
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    long long graphs = 0, marks = 0, tested = 0, found = 0;
    std::string s;
    Search solve;
    while (std::cin >> s) {
        Graph g = read(s);
        ++graphs;
        if (auxiliary) {
            assert(g.n < N);
            for (int e = 0; e < g.m; ++e) for (int f = e+1; f < g.m; ++f) {
                if ((g.incident[g.x[e]] | g.incident[g.y[e]]) & bit(f)) continue;
                ++marks;
                ++tested;
                if (solve.fits(g.splice(e,f))) {
                    ++found;
                    std::cout << s << ' ' << e << ' ' << f << std::endl;
                }
            }
            continue;
        }
        marks += g.m;
        Mask choices = full ? bit(g.m)-1 : screen(g);
        for (; choices; choices &= choices-1) {
            int e = std::countr_zero(choices);
            ++tested;
            if (solve.fits(g.contract(e))) {
                ++found;
                std::cout << s << ' ' << g.x[e] << ' ' << g.y[e] << std::endl;
            }
        }
        if (graphs%100000 == 0) std::cerr << graphs << " graphs " << tested << " tested\n";
    }
    std::cerr << graphs << " graphs " << marks << " marks " << tested << " tested "
              << found << " hits\n";
}
