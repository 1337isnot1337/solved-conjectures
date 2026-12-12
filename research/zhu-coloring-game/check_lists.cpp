// A self-contained check for Zhu's game with three old colors and one new color.
// Build with a C++17 compiler. The optional arguments select a range of orders.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <utility>
#include <vector>

using Mask = unsigned;
using Key = std::uint64_t;
using Lists = std::array<Mask, 3>;  // one FORBIDDEN set for each old color
constexpr int limit = 10;

inline Mask bit(int i) { return 1u << i; }
inline int count(Mask x) { return __builtin_popcount(x); }
inline int index_of(Mask x) { return __builtin_ctz(x); }
inline bool single(Mask x) { return x && !(x & (x - 1)); }

struct Graph {
    int n = 0;
    std::array<Mask, limit> adj{};

    Mask all() const { return bit(n) - 1; }

    Graph add(Mask neighbors) const {
        Graph h = *this;
        h.adj[n] = neighbors;
        for (int i = 0; i < n; ++i)
            if (neighbors & bit(i)) h.adj[i] |= bit(n);
        ++h.n;
        return h;
    }

    // Maximize the upper triangle over orders sorted first by degree and then
    // by counts of neighbors of each degree. Permute every tied block.
    unsigned canonical() const {
        std::array<Key, limit> label{};
        std::array<int, limit> order{};
        for (int i = 0; i < n; ++i) {
            order[i] = i;
            label[i] = Key(count(adj[i])) << 40;
            for (int j = 0; j < n; ++j)
                if (adj[i] & bit(j)) label[i] += Key(1) << (4 * count(adj[j]));
        }
        std::sort(order.begin(), order.begin() + n, [&](int a, int b) {
            return label[a] != label[b] ? label[a] > label[b] : a < b;
        });
        unsigned best = 0;
        auto visit = [&](auto &&self, int first) -> void {
            if (first == n) {
                unsigned code = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < i; ++j)
                        code = 2 * code + !!(adj[order[i]] & bit(order[j]));
                best = std::max(best, code);
                return;
            }
            int end = first + 1;
            while (end < n && label[order[first]] == label[order[end]]) ++end;
            do {
                self(self, end);
            } while (std::next_permutation(order.begin() + first, order.begin() + end));
        };
        visit(visit, 0);
        return best;
    }
};

std::vector<Graph> extend(const std::vector<Graph> &previous) {
    std::vector<Graph> result;
    std::set<unsigned> seen;
    for (const Graph &g : previous)
        for (Mask neighbors = 0; neighbors <= g.all(); ++neighbors) {
            Graph h = g.add(neighbors);
            if (seen.insert(h.canonical()).second) result.push_back(h);
        }
    return result;
}

// Use AVAILABLE sets internally. Every move deletes its vertex from all sets
// and its neighbors from the single set for the color played.
template<int k>
class Game {
    using Colors = std::array<Mask, k>;
    struct Entry {
        Key serial = 0, state = 0;
        bool value = false;
    };
    std::vector<Entry> memo = std::vector<Entry>(1u << 15);
    Key serial = 0;
    Graph graph;

    bool wins(Mask blank, Colors allowed, bool alice) {
        if (!blank) return true;
        Mask any = 0;
        for (Mask a : allowed) any |= a;
        if (any != blank) return false;
        std::sort(allowed.begin(), allowed.end());
        Key key = 2 * blank + alice;
        for (Mask a : allowed) key = (key << limit) | a;
        // The index only selects a slot. A hit requires the exact key and graph.
        Entry &e = memo[(key * 0x9e3779b97f4a7c15ULL) >> (64 - 15)];
        if (e.serial == serial && e.state == key) return e.value;
        bool result = decide(blank, allowed, alice);
        e = {serial, key, result};
        return result;
    }

    bool decide(Mask blank, const Colors &allowed, bool alice) {
        Mask danger = 0;
        for (Mask v = blank; v; v &= v - 1) {
            int i = index_of(v);
            Mask neighbors = graph.adj[i] & blank;
            int options = 0;
            Mask last = 0;
            for (Mask a : allowed) if (a & bit(i)) {
                ++options;
                last = a;
            }
            if (!alice && options == 1 && (neighbors & last)) return false;
            if (options <= count(neighbors)) danger |= bit(i);
        }
        // A permanently safe vertex has more choices than blank neighbors.
        // With one other vertex, Alice can color it at her first opportunity.
        if (!danger || single(danger)) return true;

        // A move ordering heuristic only. Keep every vertex and distinct color set.
        Mask first = danger;
        if (!alice) {
            first = 0;
            for (Mask x = danger; x; x &= x - 1) first |= graph.adj[index_of(x)];
            first &= blank;
        }
        for (Mask group : {first, blank ^ first})
            for (Mask x = group; x; x &= x - 1) {
                int i = index_of(x);
                for (int j = 0; j < k; ++j) {
                    if (!(allowed[j] & bit(i))) continue;
                    if (j && allowed[j] == allowed[j-1]) continue;
                    Colors next = allowed;
                    next[j] &= ~graph.adj[i];
                    for (Mask &a : next) a &= ~bit(i);
                    if (wins(blank ^ bit(i), next, !alice) == alice) return alice;
                }
            }
        return !alice;
    }

public:
    void reset(const Graph &g) {
        graph = g;
        ++serial;
    }

    bool start(const Lists &forbidden, bool alice) {
        Colors allowed;
        allowed.fill(graph.all());
        for (int j = 0; j < 3; ++j) allowed[j] ^= forbidden[j];
        return wins(graph.all(), allowed, alice);
    }
};

// Return a forced-pair witness anywhere in the blank graph.
// Two disjoint binary edges with a common singleton neighbor have only two
// orientations up to exchanging the binary colors. It suffices to rule out one.
bool forced_pairs(const Graph &g, const Lists &p) {
    for (int j = 0; j < 3; ++j) {
        Mask other = p[(j+1)%3] | p[(j+2)%3];
        Mask centers = p[(j+1)%3] & p[(j+2)%3] & ~p[j];
        for (Mask m = centers; m; m &= m - 1) {
            int t = index_of(m);
            Mask vertices = g.adj[t] & p[j] & ~other;
            for (Mask aa = vertices; aa; aa &= aa - 1) {
                int a = index_of(aa);
                for (Mask bb = g.adj[a] & vertices; bb; bb &= bb - 1) {
                    int b = index_of(bb);
                    Mask rest = vertices ^ bit(a) ^ bit(b);
                    for (Mask cc = rest; cc; cc &= cc - 1) {
                        int c = index_of(cc);
                        for (Mask dd = rest & g.adj[c]; dd; dd &= dd - 1) {
                            int d = index_of(dd);
                            if (g.adj[a] & bit(c)) return true;
                            Mask outside = g.all() ^ bit(t) ^ bit(a) ^ bit(b) ^ bit(c) ^ bit(d);
                            Mask x = g.adj[a] & g.adj[c] & outside;
                            Mask y = g.adj[b] & g.adj[d] & outside;
                            for (; x; x &= x - 1)
                                if (g.adj[index_of(x)] & y) return true;
                        }
                    }
                }
            }
        }
    }
    return false;
}

struct Checker {
    // Each stage has its own memo table because the stages are nested.
    Game<3> small, before_bob;
    Game<4> large, before_alice;
    Key tested = 0, flips = 0, predecessors = 0, both = 0;

    // Add a last-played vertex. Its old color at its move was j. Its
    // neighbors all now forbid j. Some subset newly began to forbid it.
    template<class Action>
    void undo(const Graph &g, const Lists &p, Action action) {
        for (int j = 0; j < 3; ++j) {
            if (j && p[j] == p[j-1]) continue;
            for (Mask nb = p[j]; ; nb = (nb - 1) & p[j]) {
                Graph h = g.add(nb);
                for (Mask restore = nb; ; restore = (restore - 1) & nb) {
                    for (int pattern = 0; pattern < 4; ++pattern) {
                        Lists q = p;
                        q[j] ^= restore;
                        if (pattern & 1) q[(j+1)%3] |= bit(g.n);
                        if (pattern & 2) q[(j+2)%3] |= bit(g.n);
                        std::sort(q.begin(), q.end());
                        action(h, q);
                    }
                    if (!restore) break;
                }
                if (!nb) break;
            }
        }
    }

    static bool bob_can_block_now(const Graph &g, const Lists &p) {
        for (int j = 0; j < 3; ++j) {
            Mask forced = p[(j+1)%3] & p[(j+2)%3];
            for (Mask v = forced; v; v &= v - 1)
                if (g.adj[index_of(v)] & ~p[j]) return true;
        }
        return false;
    }

    void inspect(const Graph &g, const Lists &p) {
        ++tested;
        if (!small.start(p, false) || large.start(p, false)) return;
        ++flips;
        if (!forced_pairs(g, p)) {
            std::cerr << "Reversal without a forced pair configuration" << std::endl;
            std::exit(3);
        }
        undo(g, p, [&](const Graph &h, const Lists &q) {
            // The restored Alice position has a three-color win by construction.
            before_alice.reset(h);
            if (before_alice.start(q, true)) return;
            ++predecessors;
            undo(h, q, [&](const Graph &f, const Lists &r) {
                // The restored Bob position has a four-color win for Bob.
                if (bob_can_block_now(f, r)) return;
                before_bob.reset(f);
                if (before_bob.start(r, false)) ++both;
            });
        });
    }

    void run(const Graph &g) {
        small.reset(g);
        large.reset(g);
        // hood[x] is the union of the neighborhoods of the vertices in x.
        Mask u = g.all();
        std::array<Mask, 256> hood{};
        for (Mask x = 1; x <= u; ++x)
            hood[x] = hood[x & (x - 1)] | g.adj[index_of(x)];
        for (Mask x = 0; x <= u; ++x)
            for (Mask y = x; y <= u; ++y) {
                // Avoid empty lists and all immediate blocking moves by Bob.
                Mask must = hood[x & y];
                Mask exclude = (x & y) | (x & hood[u ^ y]) | (y & hood[u ^ x]);
                Mask possible = u ^ exclude;
                if ((must & exclude) || possible < y) continue;
                Mask optional = possible ^ must;
                for (Mask sub = optional; ; sub = (sub - 1) & optional) {
                    Mask z = must | sub;
                    if (z < y) break;
                    inspect(g, {x, y, z});
                    if (!sub) break;
                }
            }
    }
};

int main(int argc, char **argv) {
    int first = argc > 1 ? std::atoi(argv[1]) : 1;
    int last = argc > 2 ? std::atoi(argv[2]) : 8;
    if (first < 1 || last > 8 || first > last) return 2;
    const int expected[] = {1, 1, 2, 4, 11, 34, 156, 1044, 12346};
    std::vector<Graph> graphs(1);
    std::cout << "blank graphs tested flips undo-one undo-two" << std::endl;
    for (int n = 1; n <= last; ++n) {
        graphs = extend(graphs);
        if (int(graphs.size()) != expected[n]) return 2;
        if (n < first) continue;
        Checker c;
        for (const Graph &g : graphs) c.run(g);
        std::cout << n << ' ' << graphs.size() << ' ' << c.tested << ' '
                  << c.flips << ' ' << c.predecessors << ' ' << c.both << std::endl;
        if (c.both) return 1;
    }
}
