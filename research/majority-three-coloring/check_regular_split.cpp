// Exhaust the five residual profiles in REGULAR.md. Use C++17, assertions on.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Enable assertions for this check
#endif

namespace {
constexpr int n = 10;
constexpr int limit = 1 << n;
using Cuts = std::bitset<126>; // choose the part of size five containing vertex 0
using Row = std::bitset<n>;

struct Choice {
    Row out;
    Cuts bad;
};

struct Search {
    std::array<int, n> degree{};
    std::array<std::vector<Choice>, n> choices;
    std::array<Row, n> selected{};
    std::uint64_t prefixes = 0;

    explicit Search(const std::string& profile) {
        assert(profile.size() <= n);
        for (unsigned i = 0; i < profile.size(); ++i) {
            degree[i] = profile[i] - '0';
            assert(3 <= degree[i] && degree[i] <= 5);
            assert(i == 0 || degree[i - 1] >= degree[i]);
        }
        for (int x = 0; x < n && degree[x]; ++x) {
            for (int mask = 0; mask < limit; ++mask) {
                Row out(mask);
                if (out[x] || int(out.count()) != degree[x]) continue;
                Cuts bad;
                int idx = 0;
                for (int s = 1; s < limit; s += 2) {
                    Row part(s);
                    if (part.count() != 5) continue;
                    if (!part[x]) part.flip();
                    if ((out & part).count() >= 3) bad.set(idx);
                    ++idx;
                }
                assert(idx == 126);
                assert(bad.count() == (degree[x] == 5 ? 45 : degree[x] == 4 ? 21 : 6));
                choices[x].push_back({out, bad});
            }
            assert(choices[x].size() == (degree[x] == 3 ? 84 : 126));
        }
    }

    // Vertices of equal prescribed degree with identical columns so far
    // are still interchangeable if neither has a selected row.
    bool twins(int depth, int a, int b) const {
        if (degree[a] != degree[b]) return false;
        for (int h = 0; h < depth; ++h)
            if (selected[h][a] != selected[h][b]) return false;
        return true;
    }

    bool can_cover(int depth, Cuts left) {
        ++prefixes;
        if (left.none()) return true;
        if (depth == n || !degree[depth]) return false;

        // An upper bound on how many remaining cuts the rows AFTER this
        // row can cover. Ignore overlaps and any future symmetry conditions.
        std::size_t later = 0;
        for (int i = depth + 1; i < n && degree[i]; ++i) {
            std::size_t best = 0;
            for (const Choice& w : choices[i])
                best = std::max(best, (left & w.bad).count());
            later += best;
        }

        std::array<int, n> previous{};
        for (int i = depth + 1; i < n; ++i)
            for (int j = depth + 1; j < i; ++j)
                if (twins(depth, i, j)) previous[i] = j;

        for (const Choice& w : choices[depth]) {
            Cuts rest = left & ~w.bad;
            if (rest.count() > later) continue;
            bool canonical = true;
            for (int i = depth + 1; i < n; ++i)
                if (previous[i] && w.out[i] && !w.out[previous[i]]) canonical = false;
            if (!canonical) continue;
            selected[depth] = w.out;
            if (can_cover(depth + 1, rest)) return true;
        }
        return false;
    }
};

const std::array<std::string, 5> profiles{
    "44444444", "444444433", "5444433333", "54444433", "5444444"
};

void check_degrees(int m, int left, int last, int sum, int charge, std::string active) {
    if (sum > 5 * (m - 5) + 10 || charge >= 2) return;
    if (left) {
        for (int d = 0; d <= last; ++d)
            check_degrees(m, left - 1, d, sum + d, charge + 2 * (d == 0) + (d == 1) + (d == 5),
                          d >= 3 ? active + char('0' + d) : active);
        return;
    }
    for (const auto& p : profiles) {
        if (p.size() < active.size()) continue;
        bool dominates = true;
        for (unsigned i = 0; i < active.size(); ++i)
            if (p[i] < active[i]) dominates = false;
        if (dominates) return;
    }
    std::cerr << "Uncovered degree pattern " << active << '\n';
    assert(false);
}
} // namespace

int main() {
    for (int m : {9, 10}) check_degrees(m, m, 5, 0, 0, "");
    for (const auto& p : profiles) {
        Search search(p);
        assert(!search.can_cover(0, Cuts().set()));
        std::cout << p << "  prefixes " << search.prefixes << "  no cover\n";
    }
}
