// Exhaust the residual profiles in REGULAR.md. Use C++17, assertions on.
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
template<int n>
struct Search {
    static_assert(n == 10 || n == 11);
    static constexpr int limit = 1 << n;
    using Cuts = std::bitset<n == 10 ? 126 : 462>;
    using Row = std::bitset<n>;

    struct Choice {
        Row out;
        Cuts bad;
    };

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
                for (int s = 1; s < limit; s += (n == 10 ? 2 : 1)) {
                    Row part(s);
                    if (part.count() != 5) continue;
                    if (!part[x]) part.flip();
                    if ((out & part).count() >= 3) bad.set(idx);
                    ++idx;
                }
                assert(idx == int(bad.size()));
                if (n == 10)
                    assert(bad.count() == (degree[x] == 5 ? 45 : degree[x] == 4 ? 21 : 6));
                else
                    assert(bad.count() == (degree[x] == 5 ? 181 : degree[x] == 4 ? 91 : 28));
                choices[x].push_back({out, bad});
            }
            if (n == 10)
                assert(choices[x].size() == (degree[x] == 3 ? 84 : 126));
            else
                assert(choices[x].size() == (degree[x] == 3 ? 120 : degree[x] == 4 ? 210 : 252));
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

const std::array<std::string, 8> profiles{
    "44444444", "444444433", "5444433333", "54444433", "5444444",
    "553333333", "55443333", "5544443"
};

// Enumerate the entire descending degree sequence, including its inactive tail.
void check_degrees(int m, bool six, int left, int last, int sum,
                   int zeros, int ones, int fives, std::string active) {
    if (left) {
        for (int d = 0; d <= last; ++d)
            check_degrees(m, six, left - 1, d, sum + d,
                          zeros + (d == 0), ones + (d == 1), fives + (d == 5),
                          d >= 3 ? active + char('0' + d) : active);
        return;
    }
    if (six) {
        assert(m == 10);
        if (sum > 32 || 3 * (fives * (fives - 1) / 2) + zeros * std::max(0, sum - 26) >= 9)
            return;
    } else if (sum > 5 * (m - 5) + 10 || 2 * zeros + ones + fives >= 2) {
        return;
    }
    const unsigned count = six ? 8 : 5;
    for (unsigned h = 0; h < count; ++h) {
        const auto& p = profiles[h];
        if (p.size() < active.size()) continue;
        bool dominates = true;
        for (unsigned i = 0; i < active.size(); ++i)
            if (p[i] < active[i]) dominates = false;
        if (dominates) return;
    }
    std::cerr << "Uncovered degree pattern " << active << '\n';
    assert(false);
}
const std::array<std::string, 10> profiles11{
    "44443333333", "4444433333", "44444433", "54433333333", "544433333",
    "5444433", "5533333333", "55433333", "554433", "55533"
};

template<int n>
void check(const std::string& p) {
    Search<n> search(p);
    using Cuts = typename Search<n>::Cuts;
    assert(!search.can_cover(0, Cuts().set()));
    std::cout << n << " vertices  " << p << "  prefixes " << search.prefixes << "  no cover\n";
}
} // namespace

int main() {
    for (int m : {9, 10}) check_degrees(m, false, m, 5, 0, 0, 0, 0, "");
    check_degrees(10, true, 10, 5, 0, 0, 0, 0, "");
    for (const auto& p : profiles) check<10>(p);
    for (const auto& p : profiles11) check<11>(p);
}
