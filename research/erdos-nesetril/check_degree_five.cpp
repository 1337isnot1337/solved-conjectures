// Exhaustive local check for the 32-color bound in degree-five.md.
// C++20, one thread, no input. Exit 1 on an unresolved configuration.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

namespace {
using Mask = std::uint32_t;
constexpr Mask bit(int i) { return Mask{1} << i; }
constexpr int center = 5;
constexpr int outside = 6;
constexpr int max_vertices = outside + 5 * 4;
constexpr int max_edges = 5 * 4;
constexpr int unit = 10'000'000;
constexpr int target = 2 * unit;
constexpr int weight(int loss) {
    return loss > 8 ? 0 : 1 + (3 * unit - 1) / (23 + 3 * loss);
}

struct Edge {
    int a, b;
    Mask ends() const { return bit(a) | bit(b); }
};

struct Graph {
    Mask adj[max_vertices]{};
    void join(int a, int b) {
        adj[a] |= bit(b);
        adj[b] |= bit(a);
    }
    int degree(int x) const { return std::popcount(adj[x]); }
    bool conflict(Edge e, Edge f) const {
        // Also true for a shared endpoint since all listed edges are present.
        return (adj[e.a] | adj[e.b]) & f.ends();
    }
    int loss(Edge e) const {
        int sum = 5 * std::popcount(adj[e.a] & adj[e.b]);
        Mask rest = (adj[e.a] | adj[e.b]) & ~e.ends();
        while (rest) {
            int x = std::countr_zero(rest);
            rest &= rest - 1;
            sum += std::popcount(adj[x] & rest);
        }
        return sum;
    }
};

std::int64_t graphs = 0, patterns = 0, representatives = 0, nodes = 0;

struct Selection {
    Edge edges[max_edges];
    int count = 0;

    // Below next, set bits are selected. Starting at next they are undecided.
    // The graph contains the connectors forced by the selected pairs.
    void search(const Graph& g, int next, Mask live) const {
        ++nodes;
        int correction[5]{};
        Mask arms = 0;
        for (int i = 0; i < 5; ++i) {
            correction[i] = weight(g.loss({center, i}));
            if (correction[i]) arms |= bit(i);
        }
        if (!arms) return;

        int total = 0;
        for (int j = 0; j < count; ++j) {
            if (!(live & bit(j))) continue;
            Edge e = edges[j];
            int w = weight(g.loss(e));
            if (!w) {
                if (j < next) return;
                live &= ~bit(j);
                continue;
            }
            total += w;
            for (int i = 0; i < 5; ++i) {
                if (!(e.ends() & bit(i)) && (g.adj[i] & e.ends()))
                    correction[i] -= w;
            }
        }

        // Each live edge has coefficient one or two in each arm's score.
        for (int i = 0; i < 5; ++i)
            if (2 * total + correction[i] <= target) arms &= ~bit(i);
        if (!arms) return;
        while (next < count && !(live & bit(next))) ++next;
        if (next == count) {
            int b[max_vertices]{};
            for (int j = 0; j < count; ++j) {
                if (!(live & bit(j))) continue;
                ++b[edges[j].a];
                ++b[edges[j].b];
            }
            int largest = 0;
            for (int j = 0; j < count; ++j) {
                if (!(live & bit(j))) continue;
                largest = std::max(largest, b[edges[j].a] + b[edges[j].b]);
            }
            for (int i = 0; i < 5; ++i) {
                if (!(arms & bit(i))) continue;
                int possible = 0;
                // A second arm need not have score above target.
                for (int z = 0; z < 5; ++z)
                    if (b[z] <= b[i] && g.loss({center, z}) <= 8) ++possible;
                if (largest <= possible + b[i] + 1) {
                    std::printf("Unresolved arm %d, selected mask %u\n", i,
                                static_cast<unsigned>(live));
                    std::exit(1);
                }
            }
            return;
        }

        search(g, next + 1, live & ~bit(next));
        Graph extended = g;
        Edge e = edges[next];
        for (int j = 0; j < next; ++j) {
            if (!(live & bit(j))) continue;
            Edge f = edges[j];
            if (extended.conflict(e, f)) continue;
            if (e.b < outside || f.b < outside ||
                extended.degree(e.b) == 5 || extended.degree(f.b) == 5) return;
            extended.join(e.b, f.b);
        }
        search(extended, next + 1, live);
    }
};

struct Neighborhood {
    Graph base;
    std::vector<std::array<int, 32>> symmetries;
    int copies[32]{}, remaining[5]{};

    void inspect() const {
        ++patterns;
        for (const auto& permutation : symmetries) {
            for (int s = 31; s > 0; --s) {
                if (copies[s] < copies[permutation[s]]) return;
                if (copies[s] > copies[permutation[s]]) break;
            }
        }
        ++representatives;
        Graph g = base;
        int n = outside;
        for (int s = 31; s > 0; --s) {
            for (int k = 0; k < copies[s]; ++k) {
                for (int i = 0; i < 5; ++i)
                    if (s & bit(i)) g.join(i, n);
                ++n;
            }
        }
        Selection choices;
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < n; ++j)
                if (j != center && (g.adj[i] & bit(j)) && g.loss({i,j}) <= 8)
                    choices.edges[choices.count++] = {i,j};
        // Try edges with the least constrained outer endpoints first.
        std::sort(choices.edges, choices.edges + choices.count, [&](Edge e, Edge f) {
            return g.degree(e.b) < g.degree(f.b);
        });
        choices.search(g, 0, bit(choices.count) - 1);
    }

    void signatures(int s) {
        while (s && std::popcount(static_cast<Mask>(s)) == 1) --s;
        if (!s) {
            for (int i = 0; i < 5; ++i) copies[bit(i)] = remaining[i];
            inspect();
            return;
        }
        int limit = 4;
        for (int i = 0; i < 5; ++i)
            if (s & bit(i)) limit = std::min(limit, remaining[i]);
        for (int k = 0; k <= limit; ++k) {
            copies[s] = k;
            for (int i = 0; i < 5; ++i)
                if (s & bit(i)) remaining[i] -= k;
            signatures(s - 1);
            for (int i = 0; i < 5; ++i)
                if (s & bit(i)) remaining[i] += k;
        }
    }

    void enumerate(Mask code) {
        int pos = 0;
        for (int i = 0; i < 5; ++i) {
            base.join(i, center);
            for (int j = 0; j < i; ++j)
                if (code & bit(pos++)) base.join(i, j);
        }
        std::array<int, 5> p{0,1,2,3,4};
        do {
            Mask image = 0;
            pos = 0;
            for (int i = 0; i < 5; ++i)
                for (int j = 0; j < i; ++j, ++pos)
                    if (base.adj[p[i]] & bit(p[j])) image |= bit(pos);
            if (image < code) return;
            if (image == code) {
                std::array<int, 32> action{};
                for (int s = 1; s < 32; ++s)
                    for (int i = 0; i < 5; ++i)
                        if (s & bit(i)) action[s] |= bit(p[i]);
                symmetries.push_back(action);
            }
        } while (std::next_permutation(p.begin(), p.end()));
        ++graphs;
        for (int i = 0; i < 5; ++i) remaining[i] = 5 - base.degree(i);
        signatures(31);
    }
};
} // namespace

int main() {
    for (Mask code = 0; code < bit(10); ++code) Neighborhood{}.enumerate(code);
    std::printf("Neighbor graphs %lld, patterns %lld, representatives %lld, nodes %lld\n",
                static_cast<long long>(graphs), static_cast<long long>(patterns),
                static_cast<long long>(representatives), static_cast<long long>(nodes));
    std::puts("No unresolved configurations.");
}
