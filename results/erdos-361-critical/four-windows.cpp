// Interval proof for FOUR.md. Build with c++ -O2 -std=c++17.
// The only successful exit requires every closed interval to be excluded.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using I = std::int64_t;
constexpr I scale = 5040000, cap = 7*scale, target = 30*scale;
constexpr I gap_end = 7*scale/5;
constexpr int layers = 9, cutoff = 80;
using Vector = std::array<I, layers>;
using Table = std::array<std::array<I, cutoff>, layers>;
struct Row { Vector c; I length; };

void require(bool condition) {
    if (!condition) throw std::runtime_error("certificate failed");
}

// The numerator is nonnegative except in the propagation of lower bounds.
// Signed division rounds a negative quotient toward zero.
I ceil_div(I n, I d) {
    require(d > 0);
    return n > 0 ? (n+d-1)/d : n/d;
}

I phi(I t, I y, I g = 1) {
    const I j = ceil_div(t, y);
    return ceil_div(2*j*y-t, g*j*(j+1));
}

I other(I y) {
    return std::max(phi(2*scale, y, 11), phi(9*scale, y, 8));
}

bool exceptional[cutoff][cutoff] = {};

void periods() {
    for (int d = 8; d < cutoff; ++d)
        for (int p = 1; p < d; ++p)
            for (int h = 3; h <= p; ++h)
                if (d%h == 0 && 420%(d/h) && h*((p+2)/h) <= p)
                    exceptional[d][p] = true;
}

I full(int d) {
    if (d == 9) return 3;
    if (d < 32) return 2*d/7;
    return std::min(2*d/7-1, (2*d+8)/9);
}

struct Box {
    I a, b, top, gap;   // a lower bound on the minimum, b <= modulus <= top
    int n;
    Vector y{}, span{}, window{}, upper{};
    std::vector<Row> rows;
    int nodes = 0;

    // Length left after deleting (0,a) and the first six dilates
    // [gap/i, gap_end/i] of the already excluded interval.
    I allowed(I l, I r) const {
        I cur = std::max(a, l), length = 0;
        if (gap) {
            for (I i = 6; i >= 1; --i) {
                I v = ceil_div(gap, i), w = gap_end/i;
                if (v < w && w > cur && v < r) {
                    length += std::max<I>(0, v-cur);
                    cur = w;
                }
            }
        }
        return length + std::max<I>(0, r-cur);
    }

    // Select a finite menu. Every selected row meets the budget
    // for every modulus in [b,top]. Exhaustiveness is unnecessary.
    void generate(int i, I remaining, I j, Vector c) {
        if (i == n) {
            require(n >= 2);
            if (j >= 4 && (remaining < y[n-1] || j == 8 ||
                           (c[n-1] == 0 && remaining < y.at(n-2))))
                rows.push_back({c,j});
            return;
        }
        I limit = std::min<I>({i ? 5 : 4, remaining/y[i], 8-j});
        for (I k = 0; k <= limit; ++k) {
            c[i] = k;
            generate(i+1, remaining-k*y[i], j+k, c);
        }
    }

    // Lower bounds on support size minus one, for an active summand.
    void support(int i, I low, I mass, Vector& slope, Table& p) const {
        I w = std::max<I>(1, window[i]), s = std::max<I>(1, span[i]);
        require(low <= window[i] && mass <= span[i]);
        slope[i] = std::max(low*scale/w, mass*scale/s);
        if (!i) slope[i] = std::max(slope[i], 2*scale/9);
        for (int d = 8; d < cutoff; ++d) {
            if (420%d == 0) continue;
            I v = std::max(low*d/w, mass*d/s);
            if (!i) v = std::max(v, full(d));
            if (mass > 0 && mass >= other(y[i])) v = std::max<I>(v, 1);
            I holes = std::max(2*a, std::min(2*scale, y[i]));
            while (v < d && !exceptional[d][v] && mass > 0 &&
                   (2+v)*y[i] - holes <= 2*mass*d) ++v;
            p[i][d] = v;
        }
    }

    // Smallest order of a possible obstruction, or zero if none.
    int obstruction(const Row& row, I ratio, const Table& p) const {
        if (row.c[0] >= 4) return 0;
        for (int d = 8; d < cutoff; ++d) {
            if ((ratio-scale)*d > (row.length-2)*scale) return 0;
            if (420%d == 0) continue;
            I need = 2;
            for (int i = 0; i < n && need <= d; ++i) need += row.c[i]*p[i][d];
            if (need <= d) return d;
        }
        return (ratio-scale)*cutoff > (row.length-2)*scale ? 0 : cutoff;
    }

    // A positive lower bound is strict. A zero lower bound is inclusive.
    bool exclude(Vector lo, Vector hi, int depth) {
        require(++nodes <= 10000 && depth <= 64);
        for (int rep = 0; rep < 3; ++rep) {
            for (int i = n-2; i >= 0; --i) lo[i] = std::max(lo[i],lo[i+1]);
            for (int i = 1; i < n; ++i) hi[i] = std::min(hi[i],hi[i-1]);
            I low = 0, high = 0;
            for (int i = 0; i < n; ++i) {
                if (hi[i] < lo[i] || (hi[i] == lo[i] && lo[i])) return true;
                low += lo[i];
                high += hi[i];
            }
            if (high <= scale) return true;
            const Vector before = lo, after = hi;
            Table p{};
            Vector slope{};
            I rest = scale;
            for (int i = 0; i < n; ++i) {
                I mass = std::max(low, rest);
                if (mass > 0 && mass >= upper[i]) return true;
                support(i, before[i], mass, slope, p);
                low -= before[i];
                rest -= after[i];
                hi[i] = std::min(hi[i], upper[i]-low);
                lo[i] = std::max(lo[i], scale-high+after[i]);
            }
            for (const auto& row : rows) {
                const auto& c = row.c;
                I z = 0, ratio = 0, largest = 0;
                for (int i = 0; i < n; ++i) {
                    z += c[i]*before[i];
                    ratio += c[i]*slope[i];
                    largest += c[i]*after[i];
                }
                if (largest <= top) continue;
                int bad = obstruction(row, ratio, p);
                I bound = top;
                if (bad) bound += ceil_div((row.length-2)*top, bad);
                if (z >= bound) return true;

                // Use R_j >= R_i for contiguous groups ending at i.
                for (int i = 0; i < n; ++i) if (c[i]) {
                    I slack = bound-z, weight = 0;
                    for (int j = i; j >= 0; --j) if (c[j]) {
                        slack += c[j]*before[j];
                        weight += c[j];
                        hi[i] = std::min(hi[i], ceil_div(slack, weight));
                    }
                }
                // Subtract k times the strict inequality sum R_i > 1.
                for (I k = 1; k <= 2; ++k) {
                    I slack = bound-k*scale;
                    for (int i = 0; i < n; ++i)
                        slack -= (c[i]-k)*(c[i] > k ? before[i] : after[i]);
                    if (slack <= 0) return true;
                    for (int i = 0; i < n; ++i) {
                        if (c[i] > k)
                            hi[i] = std::min(hi[i], before[i]+ceil_div(slack, c[i]-k));
                        if (c[i] < k)
                            lo[i] = std::max(lo[i], after[i]-ceil_div(slack, k-c[i]));
                    }
                }
            }
            if (lo == before && hi == after) break;
        }
        int t = 0;
        for (int i = 0; i < n; ++i) {
            if (hi[i] < lo[i] || (hi[i] == lo[i] && lo[i])) return true;
            if (hi[i]-lo[i] > hi[t]-lo[t]) t = i;
        }
        if (hi[t]-lo[t] < 2) return false;
        Vector half = lo;
        half[t] = (lo[t]+hi[t])/2;
        if (!exclude(half, hi, depth+1)) return false;
        hi[t] = half[t];
        return exclude(lo, hi, depth+1);
    }

    int check() {
        require(0 <= a && a <= b && b < top && top <= 2*scale);
        n = int(ceil_div(cap-a, b));
        require(2 <= n && n <= layers);
        Vector hi{};
        for (int i = 0; i < n; ++i) {
            y[i] = cap-i*b;
            span[i] = allowed(a, y[i]);
            window[i] = std::min(top, allowed(cap-(i+1)*top, y[i]));
            hi[i] = std::min(window[i], ceil_div(top,4));
            upper[i] = std::min(span[i], std::max(phi(target,y[i]),other(y[i])));
            if (gap) for (I j = 1; j <= 6; ++j) {
                I v = ceil_div(gap,j);
                if (v < y[i])
                    upper[i] = std::min(upper[i], std::max(phi(target,v),other(v))
                                       + allowed(v, y[i]));
            }
        }
        generate(0, target+b, 0, {});
        require(exclude({}, hi, 0));
        return nodes;
    }
};

enum class Stage { initial, extend, minimum };

void cover(Stage stage, const std::vector<I>& ends) {
    int count = 0;
    for (int i = int(ends.size())-1; i > 0; --i) {
        I b = ends[i-1], top = ends[i], a = 0, gap = 0;
        if (stage == Stage::extend) {
            // All points from top through gap_end have already been excluded.
            gap = top;
            for (int j = 2; j <= 6; ++j)
                if ((j+1)*gap <= j*gap_end) {
                    a = gap_end/j;
                    break;
                }
        }
        if (stage == Stage::minimum) {
            a = b;
            gap = 14*scale/15;
        }
        Box box{};
        box.a = a;
        box.b = b;
        box.top = top;
        box.gap = gap;
        count += box.check();
    }
    std::cout << ends.front() << " to " << ends.back() << " in "
              << ends.size()-1 << " intervals, " << count << " boxes\n";
}
}  // namespace

int main() {
    periods();
    cover(Stage::initial, {
        6*scale/5,6174000,6237000,6268500,6300000,6426000,6552000,6615000,
        6678000,6709500,6725250,6741000,6804000,6867000,6930000,6993000,
        7024500,gap_end});
    cover(Stage::extend, {
        14*scale/15,4872000,4956000,5040000,5208000,5292000,5376000,5460000,
        5544000,5712000,5796000,5880000,5922000,5943000,5953500,5964000,
        5985000,6006000,6*scale/5});
    cover(Stage::minimum, {
        7*scale/10,3601500,3675000,3822000,3969000,4116000,4263000,4410000,14*scale/15});
    cover(Stage::minimum, {
        gap_end,7434000,7623000,7812000,8190000,8379000,8473500,8568000,
        8757000,8946000,9324000,2*scale});
}
