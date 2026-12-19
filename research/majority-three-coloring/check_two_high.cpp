// Finite part of TWO-HIGH.md. Compile with g++ -std=c++17 -O3.
// Generate sums in decreasing order of the second coordinate,
// then the first. Try assigning the extra private target first.
#ifdef NDEBUG
#error "Run with assertions enabled"
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;

struct Entry {
    int column, count;
};
using Pair = array<int, 2>;
uint64_t count_profiles = 0, checked_assignments = 0, repaired = 0, count_params = 0;
vector<Pair> options;
constexpr int bit(int mask, int i) {
    return mask >> i & 1;
}
int pc(int a) {
    return static_cast<int>(bitset<8>(a).count());
}

struct Check {
    const int m, p, d, e, a, b, k, l;
    int x[8]{}, y[8]{};
    Pair recent = {7, 7};

    bool trial(int U, int V) const {
        Entry budget[6]{};
        int idx = 0;
        int required = pc(U | V) - 2;
        for (int j = 0; j < 8; j++) {
            int left = bit(U, j), right = bit(V, j);
            if (!left && !right)
                continue;
            int s = m;
            if (left)
                s = min(s, k - x[j] - d * right);
            if (right)
                s = min(s, l - y[j] - e * left);
            if (s < 0)
                return false;
            budget[idx++] = {j, s};
        }
        // Depending on p, either leave all columns intact, or try
        // each assignment of the one private target.
        for (int h = 0; h < (p ? 8 : 1); h++) {
            if (p && (!bit(V, h) || l - y[h] - e * bit(U, h) <= 0))
                continue;
            int available = 0, counts[6]{};
            for (int j = 0; j < idx; j++) {
                int z = budget[j].column;
                int c = budget[j].count;
                if (p && z == h)
                    c = min(c, l - y[h] - e * bit(U, h) - 1);
                counts[j] = c;
                available += c;
            }
            if (available < required * m)
                continue;
            // Directly construct targets. Check forbidden slots and final loads.
            int pos = 0, used[95]{}, hits[8]{};
            for (int j = idx - 1; j >= 0; j--) {
                int col = budget[j].column;
                for (int t = 0; t < counts[j] && pos < required * m; t++, pos++)
                    used[pos % m] |= 1 << col;
            }
            assert(pos == required * m);
            for (int j = 0; j < m; j++) {
                assert(((U | V) & used[j]) == used[j] && pc((U | V) ^ used[j]) == 2);
                for (int t = 0; t < 8; ++t)
                    hits[t] += bit(used[j], t);
            }
            for (int j = 0; j < 8; j++) {
                if (bit(U, j))
                    assert(hits[j] + d * bit(V, j) + x[j] <= k);
                if (bit(V, j))
                    assert(hits[j] + e * bit(U, j) + y[j] + (p && h == j) <= l);
            }
            ++checked_assignments;
            return true;
        }
        return false;
    }

    void check() {
        // The previous successful choice is just a search hint.
        // Each acceptance builds and verifies a new assignment.
        ++count_profiles;
        if (trial(recent[0], recent[1]))
            return;
        for (auto o : options)
            if (trial(o[0], o[1])) {
                recent = o;
                return;
            }
        assert(m == 4 && p == 0 && d + e == 1 && a == 1 + d && b == 1 + e);
        // Up to swapping roots, check that three loads (0,1)
        // and one (1,0) are available for the path repair.
        int rx = 0, ry = 0;
        for (int u = 0; u < 8; u++) {
            rx += x[u] == d && y[u] == e;
            ry += x[u] == e && y[u] == d;
        }
        assert(rx >= 3 && ry >= 1);
        cout << "Path repair  a b m n d e  " << a << ' ' << b << ' ' << m << ' ' << m + p << ' '
             << d << ' ' << e << "   ";
        for (int j = 0; j < 8; j++)
            cout << x[j] << ',' << y[j] << ' ';
        cout << '\n';
        ++repaired;
    }

    // Code a load pair by id = y*(a+1)+x. Fill the eight slots in
    // nonincreasing id order. The sums still needed are left and right.
    void generate(int left, int right, int first, int last) {
        int n = 8 - first;
        if (left < 0 || right < 0 || left > n * a || right > n * (last / (a + 1)))
            return;
        if (n == 1) {
            int id = right * (a + 1) + left;
            if (id > last)
                return;
            x[7] = left;
            y[7] = right;
            check();
            return;
        }
        // The next y is at least the remaining y-average. At equality
        // the remaining y agree, so x must reach the x-average.
        int lo = (right + n - 1) / n;
        for (int id = min(last, right * (a + 1) + min(a, left)); id >= lo * (a + 1); --id) {
            int v = id / (a + 1), u = id % (a + 1);
            if (u > left || left - u > (n - 1) * a)
                continue;
            if (v * n == right && u * n < left)
                continue;
            x[first] = u;
            y[first] = v;
            generate(left - u, right - v, first + 1, id);
        }
    }
};

int main() {
    for (int t : {3, 2, 1, 0})
        for (int j = 1; j <= 255; j++)
            if (pc(j) == 3)
                for (int i = 1; i <= 255; i++)
                    if (pc(i) == 3 && pc(i & j) == t)
                        options.push_back({i, j});
    assert(options.size() == 3136);
    // The proof reduces to m < 95 and a,b <= 29, with n=m+p.
    // The two endpoint tests use r=4q and values multiplied by eight.
    for (int b = 1; b <= 29; b++)
        for (int a = 1; a <= 29; a++)
            for (int p : {1, 0})
                for (int d : {1, 0})
                    for (int e : {1, 0})
                        for (int m = 0; m < 3 * max(a, b) + 8; m++) {
                            int n = m + p, du = m + a + d, dv = n + b + e;
                            if (du % 2 == 0 || dv % 2 == 0)
                                continue;
                            if (a > m + d + 1 || b > n + e + 1)
                                continue;
                            auto ok = [&](int r) {
                                int sumA = 4 * (m + a - d - 1) - 3 * a,
                                    sumB = 4 * (n + b - e - 1) - 3 * b;
                                int z = (a == m + 2) + (b == n + 2);
                                int val = r * sumA + (4 - r) * sumB + 8 * (d + e - z);
                                return val > 8 * (m + n - 1);
                            };
                            if (m >= 4 && ok(1) && ok(3))
                                continue;
                            ++count_params;
                            assert(m < 95);
                            Check c{m, p, d, e, a, b, du / 2, dv / 2};
                            c.generate(3 * a, 3 * b, 0, (a + 1) * (b + 1) - 1);
                        }
    cout << count_params << " parameter choices, " << count_profiles << " profiles, "
         << checked_assignments << " direct assignments, " << repaired << " path repairs"
         << endl;
    assert(count_params == 741 && count_profiles == 30037011 &&
           checked_assignments + repaired == count_profiles && repaired == 4);
}
