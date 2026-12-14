// Optional direct counts for Section 1 of SIGNED.md. No interpolation.
// g++ -O3 -std=c++17 signed_counts.cpp -o ./signed_counts && ./signed_counts
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

using Point = std::array<int, 3>;

// Four rational nodes 0,1,2,3. In a binary field the numbers index
// polynomials in a root of the specified primitive polynomial.
void count(int q, int polynomial = 0) {
    const int m = q - 1;
    std::vector<int> log(q, -1);
    for (int generator = 1; generator < q; ++generator) {
        std::fill(log.begin(), log.end(), -1);
        int x = 1;
        for (int j = 0; j < m && log[x] == -1; ++j) {
            log[x] = j;
            if (polynomial) {
                x *= 2;
                if (x >= q) x ^= polynomial;
            } else {
                x = x * generator % q;
            }
        }
        if (std::find(log.begin() + 1, log.end(), -1) == log.end()) break;
        assert(!polynomial);
    }
    assert(std::find(log.begin() + 1, log.end(), -1) == log.end());

    // Divide by evaluation at the first node before taking logarithms.
    std::vector<Point> b{{0, 0, 0}};  // the constant form
    for (int t = 4; t < q; ++t) {
        Point v;
        for (int i = 0; i < 3; ++i) {
            int diff = polynomial ? (t ^ (i + 1)) : t - i - 1;
            v[i] = (log[diff] - log[t] + m) % m;
        }
        b.push_back(v);
    }
    auto add = [m](const Point& x, const Point& y) {
        Point z;
        for (int i = 0; i < 3; ++i) {
            int a = x[i] + y[i];
            z[i] = a < m ? a : a - m;
        }
        return z;
    };
    auto neg = [m](const Point& v) {
        Point z;
        for (int i = 0; i < 3; ++i) z[i] = v[i] ? m - v[i] : 0;
        return z;
    };
    auto index = [m](const Point& v) { return (v[0] * m + v[1]) * m + v[2]; };

    std::vector<Point> opposite;
    for (auto v : b) opposite.push_back(neg(v));
    std::vector<std::uint8_t> mask(m * m * m);
    int n = int(b.size());
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            auto w = add(b[i], b[j]);
            for (int k = 0; k <= j; ++k) mask[index(add(w, b[k]))] |= 1;
            for (auto v : opposite) mask[index(add(w, v))] |= 2;
        }
    }
    // The other two signed sumsets are negatives of the two just marked.
    int total = 0, missed = 0, both = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            for (int k = 0; k < m; ++k) {
                Point v{i, j, k};
                int a = mask[index(v)], c = mask[index(neg(v))];
                if (a & 1) ++total;
                if (!(a | c)) ++missed;
                if (a & c & 2) ++both;
            }
        }
    }
    assert(total == n * (n + 1) * (n + 2) / 6);
    std::printf("q=%d missed=%d/%zu (%.8f) both mixed=%.8f\n",
                q, missed, mask.size(), double(missed) / mask.size(),
                double(both) / mask.size());
}

int main() {
    count(8, 11);
    count(16, 19);
    count(32, 37);
    count(64, 67);
    count(128, 131);
    count(256, 285);
    count(512, 529);
    for (int p : {7, 31, 61, 127, 251, 401, 503}) count(p);
}
