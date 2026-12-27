// Check the two-word test on connected graph6 representatives.
// Usage and data sources are in the companion note on issue 297.
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Bits = unsigned;
using Rows = std::array<Bits, 12>;

void require(bool condition, const char* what) {
    if (!condition) throw std::runtime_error(what);
}

struct Graph {
    int n;
    Bits full;
    Rows adj{};

    Graph(int order, const std::string& g) : n(order), full((1u << n) - 1) {
        int edges = n * (n - 1) / 2;
        require(int(g.size()) == 1 + (edges + 5) / 6, "graph6 record size");
        require(g[0] == 63 + n, "graph6 order");
        for (char ch : g) require(63 <= ch && ch <= 126, "graph6 byte");
        if (edges % 6)
            require(((g.back() - 63) & ((1u << (6 - edges % 6)) - 1)) == 0,
                    "nonzero graph6 padding");
        for (int j = 0, k = 0; j < n; ++j)
            for (int i = 0; i < j; ++i, ++k)
                if ((g[1 + k / 6] - 63) & (32u >> (k % 6))) {
                    adj[i] |= 1u << j;
                    adj[j] |= 1u << i;
                }
        Bits seen = 1, todo = 1;
        while (todo) {
            Bits fresh = adj[std::countr_zero(todo)] & ~seen;
            seen |= fresh;
            todo = (todo & (todo - 1)) | fresh;
        }
        require(seen == full, "disconnected graph");
    }

    Bits mul(Bits x) const {
        Bits sum = 0;
        for (; x; x &= x - 1) sum ^= adj[std::countr_zero(x)];
        return sum;
    }

    bool test(Bits x, Bits y) const {
        return ((x & mul(y)) ^ (y & mul(x))) == full;
    }

    bool has_pair() const {
        // The word with first entries x has second entries Ax.
        // Solve the n determinant equations in the first entries y of the partner.
        Bits rhs = full + 1;
        for (Bits x = full; x; --x) {
            Bits ax = mul(x);
            if ((x | ax) != full) continue;
            Rows basis{};
            bool ok = true;
            for (int i = 0; i < n && ok; ++i) {
                Bits e = 1u << i;
                Bits row = rhs | (ax & e);
                if (x & e) row ^= adj[i];
                while (row) {
                    if (row == rhs) { ok = false; break; }
                    Bits& b = basis[std::countr_zero(row)];
                    if (!b) { b = row; break; }
                    row ^= b;
                }
            }
            if (!ok) continue;
            Bits y = 0;
            for (int i = n - 1; i >= 0; --i)
                if (std::popcount(basis[i] & (y | rhs)) % 2) y |= 1u << i;
            require(test(x, y), "invalid constructed pair");
            return true;
        }
        return false;
    }

    bool has_split() const {
        // A nonempty subset of one shore summing to zero on the other
        // witnesses singularity. Try one shore per unordered bisection.
        for (Bits s = 1; s <= full; s += 2) {
            if (std::popcount(s) * 2 != n) continue;
            Bits t = s;
            while (t && (mul(t) & ~s)) t = (t - 1) & s;
            if (!t) return true;
        }
        return false;
    }

    bool brute() const {
        for (Bits x = 1; x <= full; ++x)
            for (Bits y = 1; y < x; ++y)
                if (test(x, y)) return true;
        return false;
    }
};

void example() {
    Graph graph(10, "I??~arhfw");
    require(graph.has_split(), "missing split");
    require(!graph.has_pair(), "unexpected pair");
    std::array<unsigned, 11> counts{};
    for (int i = 0; i < 59049; ++i) {
        Bits x = 0, y = 0;
        int s = i;
        for (int j = 0; j < 10; ++j) {
            int colour = s % 3 + 1;
            x |= (colour & 1u) << j;
            y |= (colour >> 1) << j;
            s /= 3;
        }
        int bad = 0;
        for (int j = 0; j < 10; ++j) {
            int different = 0;
            for (int k = 0; k < 10; ++k)
                if ((graph.adj[j] >> k) & 1u)
                    different += ((((x >> j) ^ (x >> k)) |
                                   ((y >> j) ^ (y >> k))) & 1u);
            bad += (different % 2 == 0);
        }
        ++counts[bad];
    }
    require(counts[0] == 0, "three-label test");
    std::cout << "I??~arhfw, counts by number of failures";
    for (auto c : counts) std::cout << ' ' << c;
    std::cout << '\n';
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    example();
    if (argc == 1) return 0;
    require(argc == 2, "use --all or --circle");
    std::string mode = argv[1];
    require(mode == "--all" || mode == "--circle", "bad catalogue");
    std::string g;
    std::vector<std::pair<int, int>> expected{
        {2, 1}, {4, 2}, {6, 11}, {8, 101}, {10, 3132}, {12, 1274068}};
    if (mode == "--circle")
        expected = {{2, 1}, {4, 2}, {6, 10}, {8, 81}, {10, 1403}, {12, 55554}};
    for (auto [n, count] : expected) {
        int no_pair = 0, counterexamples = 0;
        for (int j = 0; j < count; ++j) {
            require(bool(std::getline(std::cin, g)), "truncated input");
            if (!g.empty() && g.back() == '\r') g.pop_back();
            Graph graph(n, g);
            bool ok = graph.has_pair();
            if (n <= 8) require(ok == graph.brute(), "independent pair test");
            if (ok) continue;
            ++no_pair;
            if (graph.has_split()) {
                if (++counterexamples <= 3)
                    std::cout << "split without pair at order " << n << ", record "
                              << (j + 1) << ", graph6 " << g << '\n';
            }
        }
        std::cout << "order " << n << " checked " << count
                  << ", no pair " << no_pair << ", split without pair "
                  << counterexamples << '\n'
                  << std::flush;
    }
    require(!std::getline(std::cin, g), "extra input");
}
