// Closure families in the two rooted configurations of EG19-TERMINAL-TRIANGLES.md.
// Adapted from eg10's 8c3ad4eaf closure search and subsequent pentagon calculation.
// Build with a C++20 compiler. Standard output feeds check_terminal_triangles.py.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
constexpr int limit = 20;
using Mask = std::uint32_t;
using Row = std::array<int, limit>;
using Profile = std::array<int, 7>;  // counts by total depth plus one, 17..23

struct Type {
    int x, y, outside, total;
};

struct Components {
    int id[limit + 5] = {};

    explicit Components(int n) {
        for (int i = 0; i < n + 5; ++i) id[i] = i;
    }
    int find(int i) const {
        while (i != id[i]) i = id[i];
        return i;
    }
    void join(int i, int j) {
        id[find(i)] = find(j);
    }
    bool connected(Mask f) const {
        int a = find(std::countr_zero(f));
        for (Mask g = f; g; g &= g - 1) {
            if (find(std::countr_zero(g)) != a) return false;
        }
        return true;
    }
};

struct Family {
    bool pentagon;
    int depth[5] = {};
    std::vector<Type> types;
    Row label{};
    Mask branch[5] = {};
    Row prefix[5][limit] = {};
    Profile profile{};
    std::map<Profile, std::uint64_t> counts;

    explicit Family(bool pent) : pentagon(pent) {
        if (!pentagon) {
            for (int m = 17; m <= 21; ++m) types.push_back({1, 2, m, m});
            return;
        }
        depth[1] = depth[4] = 1;
        depth[2] = depth[3] = 2;
        for (int x = 1; x <= 4; ++x) {
            for (int y = x + 1; y <= 4; ++y) {
                int d = std::min(y - x, 5 - y + x);
                for (int m = 17 - d; m <= 16 + d; ++m)
                    types.push_back({x, y, m, m + depth[x] + depth[y]});
            }
        }
    }

    // Insert the next endpoint into a binary tree, using its first closest
    // old word and the height of their last common vertex.
    std::vector<Row> extensions(int n, int x, bool ordered) const {
        if (!branch[x]) return {Row{}};
        std::vector<Row> out;
        for (Mask s = branch[x]; s; s &= s - 1) {
            int j = std::countr_zero(s);
            int bound = std::min(types[label[n]].total, types[label[j]].total) / 2 - depth[x];
            for (int h = 1; h <= bound; ++h) {
                Row r{};
                bool good = true;
                for (Mask f = branch[x]; f; f &= f - 1) {
                    int i = std::countr_zero(f);
                    int u = prefix[x][i][j];
                    if (i != j && (u == h || (i < j && u > h))) {
                        good = false;
                        break;
                    }
                    r[i] = i == j ? h : std::min(h, u);
                }
                if (!good) continue;
                if (ordered && n && label[n] == label[n - 1]) {
                    for (int i = n - 2; i >= 0 && label[i] == label[n]; --i)
                        if (r[i] > r[n - 1]) good = false;
                }
                if (good) out.push_back(r);
            }
        }
        return out;
    }

    static bool allowed(int length) {
        return (17 <= length && length <= 21) || (33 <= length && length <= 42)
            || (65 <= length && length <= 85);
    }

    // Pair the closest remaining endpoints in each branch. Indices n..n+4
    // represent vertices of the central pentagon, or one apex at n.
    bool check(int n, Mask chosen) const {
        int length = 0;
        for (Mask f = chosen; f; f &= f - 1)
            length += types[label[std::countr_zero(f)]].outside;
        Components parts(n);
        int odd = 0;
        for (int x = 1; x <= (pentagon ? 4 : 2); ++x) {
            Mask a = chosen & branch[x];
            while (std::popcount(a) >= 2) {
                int best = -1, u = -1, v = -1;
                for (Mask f = a; f; f &= f - 1) {
                    int i = std::countr_zero(f);
                    for (Mask g = f & (f - 1); g; g &= g - 1) {
                        int j = std::countr_zero(g);
                        if (prefix[x][i][j] > best) {
                            best = prefix[x][i][j];
                            u = i;
                            v = j;
                        }
                    }
                }
                length -= 2 * best;
                parts.join(u, v);
                a ^= (1u << u) | (1u << v);
            }
            if (a) {
                parts.join(std::countr_zero(a), pentagon ? n + x : n);
                odd |= 1 << x;
            }
        }
        if (!pentagon || !odd) return allowed(length) || !parts.connected(chosen);

        // Both subsets of rim edges with boundary given by odd.
        for (int last : {0, 1}) {
            int edge = last, total = length;
            auto p = parts;
            for (int j = 0; j < 5; ++j) {
                edge ^= (odd >> j) & 1;
                if (edge) {
                    p.join(n + j, n + (j + 1) % 5);
                    ++total;
                }
            }
            if (!allowed(total) && p.connected(chosen)) return false;
        }
        return true;
    }

    bool subsets(int n, Mask f, int first, int left) const {
        if (!left) return check(n, f);
        for (int i = first; i + left <= n - 1; ++i)
            if (!subsets(n, f | (1u << i), i + 1, left - 1)) return false;
        return true;
    }

    void visit(int n) {
        if (n == limit) throw std::runtime_error("unexplored subtree");
        ++counts[profile];
        for (int t = n ? label[n - 1] : 0; t < static_cast<int>(types.size()); ++t) {
            label[n] = t;
            auto [x, y, outside, total] = types[t];
            auto left = extensions(n, x, true);
            auto right = extensions(n, y, false);
            ++profile[total - 17];
            branch[x] |= 1u << n;
            branch[y] |= 1u << n;
            for (const auto& a : left) {
                for (int i = 0; i < n; ++i) prefix[x][i][n] = prefix[x][n][i] = a[i];
                for (const auto& b : right) {
                    bool good = true;
                    for (int i = 0; i < n; ++i) {
                        if (!pentagon && !allowed(total + types[label[i]].total - 2 * (a[i] + b[i]))) {
                            good = false;
                            break;
                        }
                        prefix[y][i][n] = prefix[y][n][i] = b[i];
                    }
                    if (!good) continue;
                    for (int k = pentagon ? 1 : 2; k <= std::min(n, pentagon ? 4 : 3); ++k) {
                        if (!subsets(n + 1, 1u << n, 0, k)) {
                            good = false;
                            break;
                        }
                    }
                    if (good) visit(n + 1);
                }
            }
            branch[x] ^= 1u << n;
            branch[y] ^= 1u << n;
            --profile[total - 17];
        }
    }
};
}  // namespace

int main() {
    for (bool pentagon : {false, true}) {
        Family f(pentagon);
        f.visit(0);
        for (const auto& [profile, num] : f.counts) {
            std::cout << (pentagon ? 'P' : 'A');
            for (int i : profile) std::cout << ' ' << i;
            std::cout << ' ' << num << '\n';
        }
    }
}
