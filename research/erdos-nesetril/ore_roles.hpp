// Degree roles on the support of a red clique. See ORE.md.
// Inserted by check_ore.py in the anonymous namespace of enumerate_31.cpp.

struct Roles {
    struct Term {
        int x, y, base;
        Mask rest;
    };

    Mask support{}, adj[max_vertices]{};
    int degree[max_vertices]{};
    Term terms[max_vertices];
    int count = 0;

    bool possible(Mask high, Mask low, int limit) const {
        int total = 0;
        for (int i = 0; i < count; ++i) {
            auto [x, y, base, rest] = terms[i];
            int upper = base - std::popcount(low & rest);
            for (int v : {x, y}) {
                int cap = (low & bit(v)) ? 4 : 5;
                int next = (high & bit(v)) ? 4 : 5;
                upper += (cap - degree[v]) * next;
            }
            if (upper < 24) return false;
            total += weight(31 - std::min(upper, 31));
        }
        if (total <= limit) return false;

        Mask unknown = support & ~(high | low);
        if (!unknown) return true;
        int v = std::countr_zero(unknown);
        for (Mask t = unknown; t; t &= t - 1) {
            int u = std::countr_zero(t);
            if (degree[u] > degree[v]) v = u;
        }
        // Every neighbor of a known high vertex is already low.
        return possible(high | bit(v), low | adj[v], limit)
            || possible(high, low | bit(v), limit);
    }

    bool test(const Graph& g, const std::vector<Edge>& red, int limit = target) {
        for (auto e : red) support |= e.ends();
        Mask high = 0, low = 0;
        for (Mask t = support; t; t &= t - 1) {
            int v = std::countr_zero(t);
            adj[v] = g.adj[v] & support;
            degree[v] = std::popcount(adj[v]);
            if (degree[v] == 5) {
                high |= bit(v);
                low |= adj[v];
            }
        }
        if (high & low) return false;
        for (auto e : red) {
            Mask rest = (adj[e.a] | adj[e.b]) & ~e.ends();
            int base = 5 * std::popcount(rest);
            Mask t = rest;
            while (t) {
                int u = std::countr_zero(t);
                t &= t - 1;
                base -= std::popcount(adj[u] & t);
            }
            if (count == max_vertices) std::abort();
            terms[count++] = {e.a, e.b, base, rest};
        }
        return possible(high, low, limit);
    }
};

// For K_{2,3} both sides can play the high role. Each red edge loses
// two units to four-cycles. A bipartition attains upper degree 29, and
// six weights of 3/20 total exactly 9,000,000 in scaled units.
void test_roles() {
    Graph g;
    std::vector<Edge> red;
    for (int x : {0, 1}) for (int y : {2, 3, 4}) {
        g.join(x, y);
        red.push_back({x, y});
    }
    if (Roles{}.test(g, red, 9'000'000) || !Roles{}.test(g, red, 8'999'999))
        std::abort();
}
