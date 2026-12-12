// Count possible closure profiles for one pair of branches, lengths 17 to 21.
// The search allows arbitrary binary words, independent of the arm lengths.
// See COMPATIBLE.md for why the filters are necessary for a physical family.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

namespace {
constexpr int limit = 20;
using Row = std::array<int, limit>;
using Prefixes = std::array<Row, limit>;
using Profile = std::array<int, 5>;

Prefixes left, right;
Row length;
Profile counts;
std::map<Profile, std::uint64_t> profiles;

// Give all possible rows of common-prefix lengths for one more word.
// The first edge, from the apex to this branch, is included in each length.
std::vector<Row> extensions(const Prefixes& tree, int n, bool ordered) {
    if (!n) return {Row{}};
    std::vector<Row> rows;
    for (int j = 0; j < n; ++j) {
        for (int depth = 1; depth <= 11; ++depth) {
            Row row{};
            bool possible = true;
            for (int i = 0; i < n; ++i) {
                if (i == j) continue;
                int common = tree[i][j];
                if (common == depth || (i < j && common > depth)) {
                    possible = false;
                    break;
                }
                row[i] = std::min(depth, common);
            }
            if (!possible) continue;
            row[j] = depth;
            if (ordered) {
                for (int i = n - 2; i >= 0 && length[i] == length[n]; --i)
                    if (row[i] > row[n - 1]) possible = false;
                if (!possible) continue;
            }
            rows.push_back(row);
        }
    }
    return rows;
}

bool allowed(int size) {
    return (17 <= size && size <= 21) || (33 <= size && size <= 42) ||
           (65 <= size && size <= 85);
}

bool triple(int i, int j, int k) {
    if (left[i][j] >= left[j][k] || right[i][j] <= right[j][k]) return true;
    return allowed(length[i] + length[j] + length[k] -
                   2 * (left[j][k] + right[i][j]));
}

// Positive exactly if the i-j and k-l paths are vertex-disjoint.
int split(const Prefixes& tree, int i, int j, int k, int l) {
    int total = tree[i][j] + tree[k][l];
    if (total <= tree[i][k] + tree[j][l] || total <= tree[i][l] + tree[j][k])
        return 0;
    return total;
}

bool check(int n) {
    for (int i = 0; i < n; ++i) {
        if (!allowed(length[i] + length[n] - 2 * (left[i][n] + right[i][n])))
            return false;
    }
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            if (!triple(n, i, j) || !triple(i, n, j) || !triple(i, j, n))
                return false;
            for (int k = 0; k < n; ++k) {
                if (k == i || k == j) continue;
                int a = split(left, n, i, j, k);
                int b = split(right, n, j, i, k);
                if (a && b && !allowed(length[n] + length[i] + length[j] +
                                        length[k] - 2 * (a + b)))
                    return false;
            }
        }
    }
    return true;
}

void visit(int n) {
    if (n == limit) throw std::runtime_error("unexplored subtree");
    ++profiles[counts];
    auto rights = extensions(right, n, false);
    for (int l = n ? length[n - 1] : 17; l <= 21; ++l) {
        length[n] = l;
        ++counts[l - 17];
        for (auto& a : extensions(left, n, n && length[n - 1] == l)) {
            for (int i = 0; i < n; ++i) left[n][i] = left[i][n] = a[i];
            for (auto& b : rights) {
                for (int i = 0; i < n; ++i) right[n][i] = right[i][n] = b[i];
                if (check(n)) visit(n + 1);
            }
        }
        --counts[l - 17];
    }
}
}  // namespace

int main() {
    visit(0);
    for (auto& [profile, occurrences] : profiles) {
        for (int count : profile) std::cout << count << ' ';
        std::cout << occurrences << '\n';
    }
}
