// Finite certificate for two-exceptions.md. No floating point.
// g++ -std=c++17 -O3 -ftrapv check_two_exceptions.cpp -o check && ./check
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using namespace std;
using i64 = int64_t;
using i128 = __int128_t;

void check(bool ok) {
    if (!ok) throw runtime_error("certificate failed");
}

int degree(int n) { return n * (n - 1) / 2; }

// Exact first-vertex deletion up to n = 13. Store both halves in children
// through order 12, where 12! fits in int32_t. At order 13 just check.
void small() {
    vector<int32_t> plain{1}, one, two;
    i64 checked = 0;
    for (int s = 0; s <= 11; ++s) {
        int n = s + 2, a = degree(s) + 1, b = degree(s + 1) + 1, c = degree(n) + 1;
        int size = 1 << s;
        if (s) {
            vector<int32_t> next(a);
            for (int h = 0; h < s; ++h)
                for (int k = 0; k < int(plain.size()); ++k) next[k + h] += plain[k];
            plain.swap(next);
        }
        vector<int32_t> apex(size * b);
        for (int u = 0; u < size; ++u) {
            int32_t* f = &apex[u * b];
            for (int i = 0; i < s; ++i) {
                int child = (u & ((1 << i) - 1)) + ((u >> (i + 1)) << i);
                int shift = i + ((u >> i) & 1);
                for (int k = 0; k < a; ++k) f[k + shift] += one[child * a + k];
            }
            int shift = s - __builtin_popcount(u);
            for (int k = 0; k < a; ++k) f[k + shift] += plain[k];
        }
        one.swap(apex);
        vector<int32_t> next(n < 13 ? size * size * c : 0);
        for (int word = 0; word < size * size; ++word) {
            i64 f[79]{};
            auto add = [&](const int32_t* p, int shift) {
                for (int k = 0; k < b; ++k) f[k + shift] += p[k];
            };
            int u = 0, v = 0;
            for (int i = 0; i < s; ++i) {
                int type = (word >> (2 * i)) & 3;
                u += (type & 1) << i;
                v += (type >> 1) << i;
                int child = (word & ((1 << (2 * i)) - 1)) + ((word >> (2 * i + 2)) << (2 * i));
                add(&two[child * b], i + (type & 1) + (type >> 1));
            }
            // x beats y, bit 0 means the ordinary vertex loses to x or y.
            add(&one[v * b], s - __builtin_popcount(u) + 1);
            add(&one[u * b], s - __builtin_popcount(v));
            for (int k = 1; 2 * k < c; ++k) check(f[k] >= f[k - 1]);
            if (n < 13) copy(f, f + c, &next[word * c]);
            ++checked;
        }
        two.swap(next);
    }
    cout << "2-13: " << checked << " words passed" << endl;
}

// Signed outward division by a positive integer.
template<class T> T down(T a, T b) { return a / b - (a % b < 0); }
template<class T> T up(T a, T b) { return -down(-a, b); }

template<class T> struct I {
    T lo, hi;
    I operator+(I v) const { return {lo + v.lo, hi + v.hi}; }
    I operator-(I v) const { return {lo - v.hi, hi - v.lo}; }
    I operator*(I v) const {
        T a = lo * v.lo, b = lo * v.hi, c = hi * v.lo, d = hi * v.hi;
        return {min(min(a, b), min(c, d)), max(max(a, b), max(c, d))};
    }
    I divide(T b) const { return {down(lo, b), up(hi, b)}; }
    I hull(I v) const { return {min(lo, v.lo), max(hi, v.hi)}; }
    T norm() const { return max(hi, -lo); }
};

// cos(h*pi/(4*L)) for 0 <= h <= 2*L. Taylor sums through degrees
// 22 and 24 bracket cos. All powers are computed on scale R.
template<class T> I<T> cosine(int h, int L, T Q) {
    constexpr i128 R = 1000000000000000000LL;
    I<i128> x = I<i128>{3141592653589793238LL * i128(h),
                        3141592653589793239LL * i128(h)}.divide(4 * L);
    auto x2 = (x * x).divide(R);
    I<i128> t{R, R}, y = t;
    for (int j = 1; j <= 12; ++j) {
        t = (t * x2).divide(R * (2 * j - 1) * (2 * j));
        if (j % 2) y = y - t;
        else if (j == 12) y.hi += t.hi;
        else y = y + t;
    }
    return {T(down(y.lo * Q, R)), T(up(y.hi * Q, R))};
}

constexpr int limit = 199;

template<class T> struct Grid {
    int L, r;
    T Q;
    vector<I<T>> table;
    I<T> p[limit + 1];  // transitive characteristic function
    T mix1[limit + 1], mix2[limit + 1];
    Grid(int length, T scale) : L(length), Q(scale) {
        for (int i = 0; i <= 2 * L; ++i) {
            auto v = cosine(i, L, Q);
            check(v.lo <= v.hi && v.norm() <= 2 * Q);
            table.push_back(v);
        }
    }
    I<T> c(int h) const {
        int m = (abs(h) * r) % (8 * L);
        m = min(m, 8 * L - m);
        if (m <= 2 * L) return table[m];
        auto v = table[4 * L - m];
        return {-v.hi, -v.lo};
    }
    I<T> kernel(int d) const { return c(d - 1) - c(d + 1); }
    I<T> clip(I<T> v, int n, int e) const {
        T bound = e == 1 ? up(mix1[n - 1], T(n)) : up(mix2[n - 2], T(degree(n)));
        bound = min(Q, bound);
        v.hi = min(v.hi, bound);
        v.lo = max(v.lo, r * n <= 4 * L ? T(0) : -bound);
        check(v.lo <= v.hi);
        return v;
    }
    void angle(int k, int N) {
        r = 2 * k + 1;
        p[0] = {Q, Q};
        for (int j = 1; j <= N; ++j) {
            I<T> sum{0, 0};
            for (int h = 0; h < j; ++h) sum = sum + c(2 * h - j + 1);
            p[j] = (sum * p[j - 1]).divide(Q * j);
            p[j].lo = max(-Q, p[j].lo);
            p[j].hi = min(Q, p[j].hi);
        }
        for (int j = 0; j <= N - 2; ++j) {
            T a = 0, b = 0;
            for (int i = 0; i <= j; ++i) a += p[i].norm() * p[j - i].norm();
            mix1[j] = up(a, Q);
            for (int i = 0; i <= j; ++i) b += p[i].norm() * mix1[j - i];
            mix2[j] = up(b, Q);
        }
    }
};


// A block records the multiplicities of 00, 01, 10, 11. "single" removes
// one of the two distinguished vertices. "erase" removes an ordinary one.
struct Block {
    int s, wins[2], single[2], erase[4];
    array<int, 4> count;
    vector<vector<int>> orders;
};

vector<Block> blocks(int length) {
    vector<Block> v;
    map<array<int, 4>, int> rank;
    for (int s = 0; s <= length; ++s)
        for (int a = 0; a <= s; ++a)
            for (int b = 0; b <= s - a; ++b)
                for (int c = 0; c <= s - a - b; ++c) {
                    Block u{};
                    u.s = s;
                    u.count = {a, b, c, s - a - b - c};
                    u.wins[0] = b + u.count[3];
                    u.wins[1] = c + u.count[3];
                    rank[u.count] = int(v.size());
                    vector<int> word;
                    for (int t = 0; t < 4; ++t) if (u.count[t]) {
                        word.insert(word.end(), u.count[t], t);
                        --u.count[t];
                        u.erase[t] = rank.at(u.count);
                        ++u.count[t];
                    }
                    if (s <= 7) {
                        do u.orders.push_back(word);
                        while (next_permutation(word.begin(), word.end()));
                    }
                    v.push_back(move(u));
                }
    for (auto& u : v) for (int e = 0; e < 2; ++e)
        u.single[e] = rank.at({u.s - u.wins[e], u.wins[e], 0, 0});
    return v;
}

using Range = I<i64>;

// Contribution of vertices in one block to the deletion sum, scaled by Q^2.
Range contribution(const Block& u, const Range* cosines, const Range* current,
                   int index, int stride) {
    if (!u.s) return {0, 0};
    Range cost[4][18];
    for (int t = 0; t < 4; ++t) if (u.count[t]) {
        Range child = current[(u.erase[t] - index) * stride];
        int extra = (t & 1) + (t >> 1);
        for (int h = 0; h < u.s; ++h) cost[t][h] = child * cosines[2 * (h + extra)];
    }
    constexpr i64 big = i64(1) << 61;
    if (u.s <= 7) {
        Range best{big, -big};
        for (const auto& word : u.orders) {
            Range sum{0, 0};
            for (int h = 0; h < u.s; ++h) sum = sum + cost[word[h]][h];
            best = best.hull(sum);
        }
        return best;
    }
    // Start with a constant type. Optimize changes to each other type
    // separately, allowing different types to use the same positions.
    Range best{-big, big};
    for (int b = 0; b < 4; ++b) if (u.count[b]) {
        Range sum{0, 0};
        for (int h = 0; h < u.s; ++h) sum = sum + cost[b][h];
        for (int t = 0; t < 4; ++t) if (t != b && u.count[t]) {
            i64 left[18], right[18];
            for (int h = 0; h < u.s; ++h) {
                left[h] = cost[t][h].lo - cost[b][h].lo;
                right[h] = cost[b][h].hi - cost[t][h].hi;
            }
            sort(left, left + u.s);
            sort(right, right + u.s);
            for (int h = 0; h < u.count[t]; ++h) {
                sum.lo += left[h];
                sum.hi -= right[h];
            }
        }
        best.lo = max(best.lo, sum.lo);
        best.hi = min(best.hi, sum.hi);
    }
    return best;
}

void grouped(int x, int y, int z, int L) {
    int N = x + y + z + 2;
    constexpr i64 Q = i64(1) << 27;
    Grid<i64> g(L, Q);
    check(4 * L > degree(N) + N - 1);
    auto A = blocks(x), B = blocks(y), C = blocks(z);
    int db = int(C.size()), da = int(B.size()) * db, len = int(A.size()) * da;
    vector<Range> one(len), two(len);
    vector<array<i64, 10>> sums(len);
    vector<int> roots;
    for (int k = 0; k < L; ++k) {
        g.angle(k, N);
        Range tab[41], *mid = tab + 20;
        for (int h = -20; h <= 20; ++h) mid[h] = g.c(h);
        // Finish all one-exception states before the two-exception pass.
        for (int e = 1; e <= 2; ++e)
            for (int i = 0; i < int(A.size()); ++i)
                for (int j = 0; j < int(B.size()); ++j)
                    for (int l = 0; l < int(C.size()); ++l) {
                        const auto& a = A[i];
                        const auto& b = B[j];
                        const auto& c = C[l];
                        int s = a.s + b.s + c.s, n = s + e;
                        int v = a.wins[1] + b.wins[1] + c.wins[1];
                        if (e == 1 && v) continue;
                        int u = a.wins[0] + b.wins[0] + c.wins[0];
                        int index = i * da + j * db + l;
                        auto* p = &(e == 1 ? one : two)[index];
                        auto single = [&](int h) {
                            return one[a.single[h] * da + b.single[h] * db + c.single[h]];
                        };
                        auto* base = mid - (n - 1);
                        Range sum = (e == 1 ? g.p[s] : single(1)) * base[2 * u];
                        if (e == 2) sum = sum + single(0) * base[2 * v + 2];
                        sum = sum + contribution(a, base, p, i, da)
                                  + contribution(b, base + 2 * a.s, p, j, db)
                                  + contribution(c, base + 2 * (a.s + b.s), p, l, 1);
                        *p = g.clip(sum.divide(n * Q), n, e);
                        if (n == N) {
                            if (!k) roots.push_back(index);
                            for (int d = 1 + degree(n) % 2; d < n - 1; d += 2)
                                sums[index][d / 2] += (*p * g.kernel(d)).lo;
                        }
                    }
    }
    i64 least = i64(1) << 62;
    check(!roots.empty());
    for (int index : roots)
        for (int d = 1 + degree(N) % 2; d < N - 1; d += 2)
            least = min(least, sums[index][d / 2]);
    cout << N << ": " << roots.size() << " signatures, minimum " << least << endl;
    check(least > 0);
}


// Without count signatures an ordinary rank h contributes an unknown
// shift h, ..., h+e. Each distinguished vertex has any shift 0, ..., n-1.
void medium() {
    constexpr int L = 5000;
    constexpr i128 Q = i128(1) << 46;
    Grid<i128> g(L, Q);
    check(4 * L > degree(limit) + limit - 1);
    i128 sums[limit + 1][limit]{};
    for (int k = 0; k < L; ++k) {
        g.angle(k, limit);
        I<i128> prev[3]{{Q,Q}, {Q,Q}, {Q,Q}};
        for (int n = 2; n <= limit; ++n) {
            I<i128> c[limit];
            for (int i = 0; i < n; ++i) c[i] = g.c(2 * i - n + 1);
            auto all = c[0];
            for (int i = 1; i < n; ++i) all = all.hull(c[i]);
            for (int e = 2; e >= 1; --e) {
                if (n == limit && e == 1) continue;
                auto special = all * prev[e - 1];
                auto sum = e == 1 ? special : special + special;
                for (int h = 0; h < n - e; ++h) {
                    auto arg = c[h].hull(c[h + 1]);
                    if (e == 2) arg = arg.hull(c[h + 2]);
                    sum = sum + arg * prev[e];
                }
                prev[e] = g.clip(sum.divide(n * Q), n, e);
            }
            prev[0] = g.p[n];
            if (n >= 21)
                for (int d = 1 + degree(n) % 2; d < n - 1; d += 2)
                    sums[n][d] += (prev[2] * g.kernel(d)).lo;
        }
    }
    int checked = 0;
    i128 least = Q * Q;
    for (int n = 21; n <= limit; ++n)
        for (int d = 1 + degree(n) % 2; d < n - 1; d += 2) {
            ++checked;
            least = min(least, sums[n][d]);
        }
    cout << "21-199: " << checked << " bonds, minimum / Q rounded down "
         << i64(down(least, Q)) << endl;
    check(least > 0);
}

int main() {
    small();
    grouped(4, 4, 4, 43);
    grouped(4, 5, 4, 43);
    grouped(7, 7, 0, 43);
    grouped(10, 5, 0, 44);
    grouped(13, 3, 0, 44);
    grouped(17, 0, 0, 63);
    grouped(18, 0, 0, 63);
    medium();
}
