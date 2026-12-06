// For six complex unit numbers, use all 32 sign vectors up to common negation.
// With q(k,e) = |sum_j e_j z_j^k|^2, certify for every phase configuration
//
//   sum_{k=1,2; e} log q(k,e) < 128 log(2) - 1/2.
//
// This bounds the geometric mean of the 64 absolute values by 2 exp(-1/256).
// All analytic estimates below use integer endpoint intervals with denominator
// 2^24. Compile with a C++17 compiler providing signed 128-bit integers, e.g.
// c++ -O2 -std=c++17 verify_six_sign_doubling.cpp -o verify_six_sign_doubling
// and run ./verify_six_sign_doubling. A failed bound exits unsuccessfully.

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
using Int = std::int64_t;
using Wide = __int128_t;
constexpr Int unit = 1 << 24;
constexpr unsigned max_depth = 9;
constexpr int first_exponent = -52, last_exponent = 128;
using Box = std::array<int, 5>;

Int floor_div(Wide value, Int denominator) {
    if (denominator <= 0)
        std::abort();
    return static_cast<Int>(value >= 0 ? value / denominator
                                       : -((-value + denominator - 1) / denominator));
}
Int ceil_div(Wide value, Int denominator) {
    return -floor_div(-value, denominator);
}

struct Interval {
    Int lo, hi;
};
Interval integer(Int x) {
    return {x * unit, x * unit};
}
Interval rational(Int a, Int b) {
    return {floor_div(Wide(a) * unit, b), ceil_div(Wide(a) * unit, b)};
}
Interval operator+(Interval a, Interval b) {
    return {a.lo + b.lo, a.hi + b.hi};
}
Interval operator-(Interval a) {
    return {-a.hi, -a.lo};
}
Interval operator-(Interval a, Interval b) {
    return a + -b;
}
Interval times(Interval a, Int factor) {
    return factor >= 0 ? Interval{a.lo * factor, a.hi * factor} : -times(a, -factor);
}
Interval divide(Interval a, Int denom) {
    return {floor_div(a.lo, denom), ceil_div(a.hi, denom)};
}
Interval operator*(Interval a, Interval b) {
    Wide ll = Wide(a.lo) * b.lo, lh = Wide(a.lo) * b.hi;
    Wide hl = Wide(a.hi) * b.lo, hh = Wide(a.hi) * b.hi;
    return {floor_div(std::min({ll, lh, hl, hh}), unit),
            ceil_div(std::max({ll, lh, hl, hh}), unit)};
}
Int abs_upper(Interval a) {
    return std::max(-a.lo, a.hi);
}

Int isqrt(Int n) {
    Int lo = 0, hi = 2 * unit + 1;
    if (n < 0 || Wide(hi) * hi <= n)
        std::abort();
    while (hi - lo > 1) {
        Int mid = (lo + hi) / 2;
        if (Wide(mid) * mid <= n)
            lo = mid;
        else
            hi = mid;
    }
    return lo;
}
Interval square_root(Interval x) {
    Int lo = isqrt(x.lo * unit), hi = isqrt(x.hi * unit);
    return {lo, hi + (hi * hi < x.hi * unit)};
}
Interval positive_ratio(Interval a, Interval b) {
    if (a.lo < 0 || b.lo <= 0)
        std::abort();
    return {floor_div(Wide(a.lo) * unit, b.hi), ceil_div(Wide(a.hi) * unit, b.lo)};
}

struct Phase {
    Interval c, s;
};
Phase multiply(Phase a, Phase b) {
    return {a.c * b.c - a.s * b.s, a.s * b.c + a.c * b.s};
}
std::array<std::vector<Phase>, max_depth + 1> grid;
std::array<Interval, last_exponent - first_exponent + 1> heights, weights;
Interval log_two;

void initialize() {
    // log(2)=2*atanh(1/3). The positive tail after exponent 19 is <1/unit.
    log_two = integer(0);
    Int power_of_three = 3;
    for (Int j = 0; j < 10; ++j) {
        log_two = log_two + rational(2, (2 * j + 1) * power_of_three);
        power_of_three *= 9;
    }
    if (Wide(9) * unit >= Wide(4) * 21 * power_of_three)
        std::abort();
    ++log_two.hi;

    Interval root = integer(2);
    for (int i = 0; i < 4; ++i)
        root = square_root(root);
    std::array<Interval, 16> powers;
    powers[0] = integer(1);
    for (int i = 1; i < 16; ++i)
        powers[i] = powers[i - 1] * root;
    auto power_two = [&](int j) {
        int quotient = static_cast<int>(floor_div(j, 16));
        Interval base = powers[j - 16 * quotient];
        return quotient >= 0 ? times(base, Int(1) << quotient) : divide(base, Int(1) << -quotient);
    };
    for (int j = first_exponent; j <= last_exponent; ++j) {
        heights[j - first_exponent] = power_two(j);
        weights[j - first_exponent] = power_two(-j);
    }

    Phase step{integer(0), integer(1)};
    for (unsigned d = 0; d <= max_depth; ++d) {
        int n = 1 << d;
        // The primitive angle is pi/(2n). Build its first quadrant, then rotate.
        std::vector<Phase> quadrant{{integer(1), integer(0)}};
        for (int i = 1; i < n; ++i)
            quadrant.push_back(multiply(quadrant.back(), step));
        for (int i = 0; i < 4 * n; ++i) {
            Phase v = quadrant[i % n];
            for (int turn = 0; turn < i / n; ++turn)
                v = {-v.s, v.c};
            grid[d].push_back(v);
        }
        Interval next_c = square_root(divide(integer(1) + step.c, 2));
        step = {next_c, positive_ratio(step.s, times(next_c, 2))};
    }
}

// Negating each z_j separately preserves both sign products: it permutes
// the first set of signs and leaves the squares unchanged. Rotate, sort on
// the circle of length pi, and put a largest gap between the last phase and
// zero. Reflect around the midpoint of the occupied arc so the first internal
// gap is no greater than the last internal gap. These are only necessary
// exclusions on the closed cells [cell[i],cell[i]+1] in units of pi/n.
bool feasible(const Box &cell, int n) {
    if (!std::is_sorted(cell.begin(), cell.end()))
        return false;
    int largest = n - cell.back();
    if (cell.front() > largest || cell.front() > cell[4] + 1 - cell[3])
        return false;
    for (int i = 1; i < 5; ++i)
        if (cell[i] - cell[i - 1] - 1 > largest)
            return false;
    return true;
}

int choose_exponent(Int target) {
    // This choice only controls speed. Every listed exponent gives a valid tangent.
    auto it = std::lower_bound(heights.begin(), heights.end(), target,
                               [](Interval h, Int x) { return h.lo < x; });
    int i = static_cast<int>(it - heights.begin());
    if (i == 0)
        return first_exponent;
    if (i == static_cast<int>(heights.size()))
        return last_exponent;
    if (target - heights[i - 1].lo < heights[i].lo - target)
        --i;
    return first_exponent + i;
}

Int upper(const Box &cell, unsigned depth) {
    int n = 1 << depth;
    // Every varying coordinate is within pi/(2n) of its center. For
    // pi<355/113 one may use pi=16 atan(1/5)-4 atan(1/239) and the first
    // five and two terms, respectively, of their alternating expansions.
    Interval radius = {0, rational(355, 226 * n).hi};
    std::array<Interval, 6> gradient{};
    Interval bound{};
    for (int k = 1; k <= 2; ++k) {
        std::array<Phase, 6> z;
        z[0] = {integer(1), integer(0)};
        for (int i = 1; i < 6; ++i)
            z[i] = grid[depth][(k * (2 * cell[i - 1] + 1)) % (4 * n)];
        auto radius_floor = times(radius * radius, 12 * k * k);
        Int height_floor = std::max(rational(3, 25).hi, radius_floor.hi);
        std::array<Interval, 32> coeff;
        int exponent_sum = 0;
        // For any height h=2^(j/16), log(q) <= log(h) + q/h - 1.
        // If q vanishes the original product is zero and this bound still
        // applies by continuity. Keep the weighted sum at the cell center.
        for (int bits = 0; bits < 32; ++bits) {
            Phase sum = z[0];
            for (int i = 1; i < 6; ++i) {
                Int sign = (bits & (1 << (i - 1))) ? -1 : 1;
                sum = {sum.c + times(z[i].c, sign), sum.s + times(z[i].s, sign)};
            }
            Interval q = sum.c * sum.c + sum.s * sum.s;
            int exponent = choose_exponent(std::max(height_floor, q.hi));
            coeff[bits] = weights[exponent - first_exponent];
            exponent_sum += exponent;
            bound = bound + q * coeff[bits] - integer(1);
        }
        bound = bound + divide(times(log_two, exponent_sum), 16);
        // Walsh transform of the 32 inverse tangent heights.
        for (int step = 1; step < 32; step *= 2) {
            for (int start = 0; start < 32; start += 2 * step) {
                for (int t = 0; t < step; ++t) {
                    Interval x = coeff[start + t], y = coeff[start + t + step];
                    coeff[start + t] = x + y;
                    coeff[start + t + step] = x - y;
                }
            }
        }
        // The terms depending on phase displacement are a sum of
        // 2 C_ij cos(k(theta_i-theta_j)), where C_ij=sum_e e_i e_j / h_e.
        // The mask extracts C_ij. Add the gradient across both frequencies
        // before maximizing it. Taylor's quadratic remainder is bounded by
        // |C_ij| k^2 (r_i+r_j)^2, with r_0=0.
        for (int i = 0; i < 6; ++i)
            for (int j = i + 1; j < 6; ++j) {
                int mask = (i ? 1 << (i - 1) : 0) | (1 << (j - 1));
                Interval co = coeff[mask];
                Interval sine = z[i].s * z[j].c - z[i].c * z[j].s;
                Interval derivative = times(co * sine, -2 * k);
                gradient[i] = gradient[i] + derivative;
                gradient[j] = gradient[j] - derivative;
                Interval displacement = times(radius, i ? 2 : 1);
                bound =
                    bound + times(Interval{0, abs_upper(co)} * displacement * displacement, k * k);
            }
    }
    for (int i = 1; i < 6; ++i)
        bound = bound + Interval{0, abs_upper(gradient[i])} * radius;
    return bound.hi;
}

std::array<std::uint64_t, max_depth + 1> visited{}, certified{};
Int worst = std::numeric_limits<Int>::min();
void visit(const Box &cell, unsigned depth) {
    if (!feasible(cell, 1 << depth))
        return;
    ++visited[depth];
    Int result = upper(cell, depth);
    if (result < 128 * log_two.lo - unit / 2) {
        ++certified[depth];
        worst = std::max(worst, result);
        return;
    }
    if (depth == max_depth) {
        std::cerr << "unresolved box at maximum depth\n";
        std::exit(1);
    }
    for (int bits = 0; bits < 32; ++bits) {
        Box sub;
        for (int i = 0; i < 5; ++i)
            sub[i] = 2 * cell[i] + ((bits >> i) & 1);
        visit(sub, depth + 1);
    }
}

int main() {
    initialize();
    visit({}, 0);
    for (unsigned i = 0; i <= max_depth; ++i)
        if (visited[i])
            std::cout << i << " " << visited[i] << " " << certified[i] << "\n";
    std::cout << "largest certified upper numerator " << worst << " / " << unit << "\n";
    std::cout << "all cells prove log squared product < 128 log(2) - 1/2\n";
}
