#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Int = int64_t;
using Wide = __int128_t;
constexpr Int S = Int{1} << 34; // Each integer endpoint denotes its value divided by S.
struct Interval {
    Int lo, hi;
};
Int floor_div(Wide numerator, Wide denominator) {
    auto quotient = numerator / denominator;
    return quotient - (numerator % denominator < 0);
}
Int ceil_div(Wide numerator, Wide denominator) { return -floor_div(-numerator, denominator); }
Interval rat(Int numerator, Int denominator = 1) {
    return {floor_div(Wide{numerator} * S, denominator),
            ceil_div(Wide{numerator} * S, denominator)};
}
Interval operator+(Interval x, Interval y) { return {x.lo + y.lo, x.hi + y.hi}; }
Interval operator-(Interval x, Interval y) { return {x.lo - y.hi, x.hi - y.lo}; }
Interval operator*(Interval x, Interval y) {
    std::array<Wide, 4> terms = {Wide{x.lo} * y.lo, Wide{x.lo} * y.hi, Wide{x.hi} * y.lo,
                                 Wide{x.hi} * y.hi};
    auto [minimum, maximum] = std::minmax_element(terms.begin(), terms.end());
    return {floor_div(*minimum, S), ceil_div(*maximum, S)};
}
Interval reciprocal(Interval x) {
    if (x.lo <= 0)
        throw std::logic_error("nonpositive reciprocal");
    return {floor_div(Wide{S} * S, x.hi), ceil_div(Wide{S} * S, x.lo)};
}
Interval operator/(Interval x, Interval y) { return x * reciprocal(y); }
Int root_floor(Wide n) {
    // Floating point supplies a seed. Integer squares decide the result.
    Int answer = std::sqrt(static_cast<long double>(n));
    while (Wide{answer} * answer > n)
        --answer;
    while (Wide{answer + 1} * (answer + 1) <= n)
        ++answer;
    return answer;
}
Interval root(Interval x) {
    const Wide lo = Wide{std::max<Int>(0, x.lo)} * S;
    const Wide hi = Wide{std::max<Int>(0, x.hi)} * S;
    Int upper = root_floor(hi);
    return {root_floor(lo), upper + (Wide{upper} * upper < hi)};
}
void raise_lower(Interval &x, Interval y) { x.lo = std::max(x.lo, y.lo); }
void lower_upper(Interval &x, Interval y) { x.hi = std::min(x.hi, y.hi); }
bool nonempty(Interval x) { return x.lo <= x.hi; }
bool within(Interval x, Interval low, Interval high) { return x.lo >= low.hi && x.hi <= high.lo; }

const Interval one = rat(1), two = rat(2), half = rat(1, 2);
const Interval order_floor = rat(31, 40);
const Interval target = rat(259, 500);
const Interval near_a_lo = rat(13, 100), near_a_hi = rat(195, 1000);
const Interval near_b_lo = rat(80, 100), near_b_hi = rat(875, 1000);
const Interval near_d = rat(7, 100);

// Enclose the value and five first derivatives of an expression on a box.
struct Jet {
    Interval value;
    std::array<Interval, 5> gradient{};
    Jet(Interval value) : value(value) {}
};
Jet operator+(const Jet &x, const Jet &y) {
    Jet z(x.value + y.value);
    for (int i = 0; i < 5; ++i)
        z.gradient[i] = x.gradient[i] + y.gradient[i];
    return z;
}
Jet operator-(const Jet &x, const Jet &y) {
    Jet z(x.value - y.value);
    for (int i = 0; i < 5; ++i)
        z.gradient[i] = x.gradient[i] - y.gradient[i];
    return z;
}
Jet operator*(const Jet &x, const Jet &y) {
    Jet z(x.value * y.value);
    for (int i = 0; i < 5; ++i)
        z.gradient[i] = x.value * y.gradient[i] + y.value * x.gradient[i];
    return z;
}
struct DifferentiationDomain {};
Jet root(const Jet &x) {
    Jet z(root(x.value));
    if (z.value.lo == 0)
        throw DifferentiationDomain{};
    const auto inv = reciprocal(two * z.value);
    for (int i = 0; i < 5; ++i)
        z.gradient[i] = inv * x.gradient[i];
    return z;
}
Jet reciprocal(const Jet &x) {
    Jet z(reciprocal(x.value));
    const auto factor = rat(0) - z.value * z.value;
    for (int i = 0; i < 5; ++i)
        z.gradient[i] = factor * x.gradient[i];
    return z;
}

template <bool pencil, class T>
std::array<T, pencil ? 4 : 2> bounds(const std::array<T, 5> &box, bool upper_half) {
    const auto &[r, s, d, x, y] = box;
    T p = one - r, a = half * p * s, b = r * s;
    T v = root(p * (one - b * (one - two * d + d * y)));
    T u = root(r * (one - a * (one - two * d + d * x)));
    T crossing = two * p * r * root(s) * (one - d);
    T mix = reciprocal(root(s)) + d * (root(p * (one - b * (one - x) * (one - x))) +
                                       root(r * (one - a * (one - y) * (one - y))));
    T mixed = upper_half ? p * mix + (r - p) * u : r * mix + (p - r) * v;
    if constexpr (pencil) {
        T pencil_u = (one - a * (one - d)) * reciprocal(root(s));
        T mixed_pencil = upper_half ? p * mix + (r - p) * pencil_u : mixed;
        return {half * (p * v + r * u + crossing), half * (mixed + crossing),
                half * (p * v + r * pencil_u + crossing), half * (mixed_pencil + crossing)};
    } else {
        return {half * (p * v + r * u + crossing), half * (mixed + crossing)};
    }
}

template <class Bounds> bool centered_proof(const std::array<Interval, 5> &box, Bounds bounds) {
    std::array<Jet, 5> jets{box[0], box[1], box[2], box[3], box[4]};
    std::array<Interval, 5> center, extents;
    for (int i = 0; i < 5; ++i) {
        jets[i].gradient[i] = one;
        const Int coordinate = (box[i].lo + box[i].hi) / 2;
        center[i] = {coordinate, coordinate};
        extents[i] = box[i] - center[i];
    }
    try {
        const auto derivatives = bounds(jets);
        const auto at_center = bounds(center);
        auto combine = [&](int left, int right, Interval weight) {
            // A convex combination remains an upper bound. Apply the
            // first-order mean value formula over the entire closed box.
            Interval bound = weight * at_center[left] + (one - weight) * at_center[right];
            for (int i = 0; i < 5; ++i) {
                auto gradient = weight * derivatives[left].gradient[i] +
                                (one - weight) * derivatives[right].gradient[i];
                bound = bound + gradient * extents[i];
            }
            return bound.hi < target.lo;
        };
        for (int i = 0; i < (int)at_center.size(); ++i)
            if (combine(i, i, one))
                return true;

        // The floating estimate only chooses a candidate for exact checking.
        int best_left = 0, best_right = 1, favorite = 0;
        double best_score = 0.;
        for (int left = 0; left < (int)at_center.size(); ++left)
            for (int right = left + 1; right < (int)at_center.size(); ++right)
                for (int t = 1; t < 8; ++t) {
                    double weight = t / 8.;
                    double score = weight * at_center[left].hi + (1 - weight) * at_center[right].hi;
                    for (int i = 0; i < 5; ++i) {
                        double lo = weight * derivatives[left].gradient[i].lo +
                                    (1 - weight) * derivatives[right].gradient[i].lo;
                        double hi = weight * derivatives[left].gradient[i].hi +
                                    (1 - weight) * derivatives[right].gradient[i].hi;
                        score += std::max(lo * extents[i].lo, hi * extents[i].hi) / S;
                    }
                    if (favorite == 0 || score < best_score) {
                        best_left = left;
                        best_right = right;
                        favorite = t;
                        best_score = score;
                    }
                }
        return combine(best_left, best_right, rat(favorite, 8));
    } catch (DifferentiationDomain) {
        return false;
    }
}

template <size_t count>
bool bisect(std::array<Interval, count> box, const std::array<double, count> &weights,
            std::vector<std::array<Interval, count>> &pending) {
    size_t motion = 0;
    for (size_t i = 1; i < count; ++i)
        if (weights[i] * (box[i].hi - box[i].lo) >
            weights[motion] * (box[motion].hi - box[motion].lo))
            motion = i;
    const auto mid = (box[motion].lo + box[motion].hi) / 2;
    if (mid == box[motion].lo)
        return false;
    auto upper = box;
    box[motion].hi = mid;
    upper[motion].lo = mid;
    pending.push_back(upper);
    pending.push_back(box);
    return true;
}

const Interval pencil_t_lo = rat(17, 100), pencil_t_hi = rat(22, 100);
const Interval pencil_b_lo = rat(81, 100), pencil_b_hi = rat(87, 100);
const Interval pencil_d = rat(6, 100), pencil_weight = rat(13, 25);

bool verify_pencil_near() {
    using Box = std::array<Interval, 3>;
    std::vector<Box> pending{
        {{{pencil_t_lo.lo, pencil_t_hi.hi}, {pencil_b_lo.lo, pencil_b_hi.hi}, {0, S}}}};
    int visited = 0;
    while (!pending.empty()) {
        auto box = pending.back();
        pending.pop_back();
        ++visited;
        auto [t, b, x] = box;
        raise_lower(b, reciprocal(one + t));
        if (!nonempty(b))
            continue;
        auto a = t * b;
        Interval y{0, std::min<Int>(S, (one + pencil_d - x).hi)};
        auto v = root(two * a * (one - b * (one - x) * (one - x)));
        auto u = root(b * (one - a * (one - y) * (one - y)));
        auto slope = v + u - two * b +
                     (half * b - a) * (one - pencil_weight +
                                       half * pencil_weight * (two - x) * root(b / (one - a)));
        if (slope.hi <= 0)
            continue;
        if (!bisect(box, {2., 3., 1.}, pending))
            return false;
    }
    std::cout << "Pencil near maximum: " << visited << " boxes\n";
    return true;
}

bool verify_near() {
    using Box = std::array<Interval, 3>;
    std::vector<Box> pending{
        {{{near_a_lo.lo, near_a_hi.hi}, {near_b_lo.lo, near_b_hi.hi}, {0, S}}}};
    int visited = 0;
    while (!pending.empty()) {
        auto box = pending.back();
        pending.pop_back();
        ++visited;
        auto [a, b, x] = box;
        lower_upper(b, one - a);
        if (!nonempty(b))
            continue;
        Interval y{0, std::min<Int>(S, (one + near_d - x).hi)};
        Interval va = root(two * a * (one - b * (one - x) * (one - x)));
        Interval ub = root(b * (one - a * (one - y) * (one - y)));
        Interval slope =
            va + ub - two * b + (half * b - a) * b * (two - x) / (two * root(b * (one - a)));
        if (slope.hi <= 0)
            continue;
        if (!bisect(box, {2., 3., 1.}, pending))
            return false;
    }
    std::cout << "Near maximum: " << visited << " boxes\n";
    return true;
}
template <bool pencil> bool verify_rest() {
    using Box = std::array<Interval, 5>;
    const Interval first_r{rat(11, 29).lo, half.hi}, second_r{half.lo, S};
    const Interval order{order_floor.lo, (pencil ? rat(29, 11) : rat(29, 20)).hi};
    const Interval deletion{0, (pencil ? rat(46, 100) : rat(27, 100)).hi}, unit{0, S};
    std::vector<Box> pending{{{first_r, order, deletion, unit, unit}},
                             {{second_r, order, deletion, unit, unit}}};
    int64_t visited = 0, count_near = 0;
    while (!pending.empty()) {
        auto box = pending.back();
        pending.pop_back();
        ++visited;
        auto &[r, s, d, x, y] = box;
        if constexpr (pencil) {
            lower_upper(r, reciprocal(s));
            if (!nonempty(r))
                continue;
            lower_upper(s, reciprocal(r));
            raise_lower(s, two / (one + r));
        } else {
            lower_upper(r, two / s - one);
            if (!nonempty(r))
                continue;
            lower_upper(s, two / (one + r));
        }
        raise_lower(s, order_floor / ((one - d) * (one - d)));
        if (!nonempty(s))
            continue;
        const Interval p = one - r;
        const Interval a = p * s * half, b = r * s;
        bool near;
        if constexpr (pencil) {
            near = within(half * p / r, pencil_t_lo, pencil_t_hi) &&
                   within(b, pencil_b_lo, pencil_b_hi) && d.hi <= pencil_d.lo;
        } else {
            near = within(a, near_a_lo, near_a_hi) && within(b, near_b_lo, near_b_hi) &&
                   d.hi <= near_d.lo;
        }
        if (near) {
            ++count_near;
            continue;
        }
        lower_upper(d, one - root(order_floor / s));
        lower_upper(d, x);
        lower_upper(d, y);
        if (!nonempty(d))
            continue;
        raise_lower(x, d);
        raise_lower(y, d);
        lower_upper(x, one + d - y);
        lower_upper(y, one + d - x);
        if (!nonempty(x) || !nonempty(y))
            continue;

        const bool upper_half = r.lo >= half.hi;
        const auto ordinary = bounds<pencil>(box, upper_half);
        if (std::any_of(ordinary.begin(), ordinary.end(),
                        [](Interval value) { return value.hi < target.lo; }))
            continue;
        if (centered_proof(box, [&](const auto &variables) {
                return bounds<pencil>(variables, upper_half);
            }))
            continue;

        if (!bisect(box, {1.4, .7, 1., 1.05 * d.hi / S, 1.05 * d.hi / S}, pending))
            return false;
    }
    std::cout << (pencil ? "Pencil outside maximum: " : "Outside maximum: ") << visited
              << " boxes, " << count_near << " using near bound\n";
    return true;
}

template <class T> std::array<T, 5> singleton_mixed_caps(const std::array<T, 5> &box) {
    const auto &[r, s, d, xi, eta] = box;
    const T b = r * s, tau = one - d;
    const T z = one - two * d + d * xi;
    const T exterior_ratio = (one - b) * reciprocal(b);
    return {half, tau - half * b * z, b * tau - half * b * z + half * exterior_ratio,
            half - d * (b * xi - b + half), half - half * d * (xi - exterior_ratio)};
}

template <class T>
std::array<T, 12> quadratic_bounds(const std::array<T, 5> &box, bool upper_half, size_t cap_index) {
    const auto &[r, s, d, xi, eta] = box;
    const T p = one - r, a = half * p * s, b = r * s;
    const T tau = one - d;
    const T z = one - two * d + d * xi, w = one - two * d + d * eta;
    const T var_x = d * (xi - d), var_y = d * (eta - d);
    const T v2 = p * (one - b * w), u2 = r * (one - a * z);
    const T root_s = root(s);
    const T crossing = two * p * r * root_s * tau;
    const T h = singleton_mixed_caps(box)[cap_index];
    auto dual = [&](const T &singleton_weight, Interval mu, Interval nu) {
        const T x = p - mu * tau, y = singleton_weight - (mu + nu) * tau;
        return half * ((mu + nu * h) * reciprocal(root_s) + root(v2 * (x * x + mu * mu * var_x)) +
                       root(u2 * (y * y + (mu + nu) * (mu + nu) * var_y)) + crossing);
    };
    const auto prior = bounds<false>(box, upper_half);
    const T row_cap = (half + b * d * (one - xi) * reciprocal(tau)) * reciprocal(root_s);
    const T row_bound = half * (p * root(v2) + r * row_cap + crossing);
    return {prior[0], prior[1], row_bound, dual(r, rat(10, 40), rat(4, 40)),
            dual(r, rat(9, 40), rat(5, 40)), dual(r, rat(11, 40), rat(3, 40)),
            dual(r, rat(8, 40), rat(6, 40)), dual(r, rat(12, 40), rat(2, 40)),
            dual(r, rat(0), rat(16, 40)), dual(r, rat(14, 40), rat(0)),
            dual(r, rat(10, 40), rat(2, 40)), dual(r, rat(10, 40), rat(0))};
}

bool verify_quadratic() {
    using Box = std::array<Interval, 5>;
    const Interval first_r{rat(11, 29).lo, half.hi}, second_r{half.lo, S};
    const Interval s_range{order_floor.lo, rat(29, 11).hi};
    const Interval d_range{0, rat(46, 100).hi}, unit{0, S};
    std::vector<Box> pending{{{first_r, s_range, d_range, unit, unit}},
                             {{second_r, s_range, d_range, unit, unit}}};
    int64_t visited = 0;
    while (!pending.empty()) {
        auto box = pending.back();
        pending.pop_back();
        ++visited;
        auto &[r, s, d, xi, eta] = box;
        lower_upper(r, reciprocal(s));
        if (!nonempty(r))
            continue;
        lower_upper(s, reciprocal(r));
        raise_lower(s, two / (one + r));
        raise_lower(s, order_floor / ((one - d) * (one - d)));
        if (!nonempty(s))
            continue;
        lower_upper(d, one - root(order_floor / s));
        lower_upper(d, xi);
        lower_upper(d, eta);
        if (!nonempty(d))
            continue;
        raise_lower(xi, d);
        raise_lower(eta, d);
        lower_upper(xi, one + d - eta);
        lower_upper(eta, one + d - xi);
        if (!nonempty(xi) || !nonempty(eta))
            continue;

        // Each cap holds throughout the box. This selection only affects running time.
        const auto caps = singleton_mixed_caps(box);
        const size_t cap = std::min_element(caps.begin(), caps.end(),
            [](Interval x, Interval y) { return x.hi < y.hi; }) - caps.begin();
        const bool upper_half = r.lo >= half.hi;
        const auto upper = quadratic_bounds(box, upper_half, cap);
        if (std::any_of(upper.begin(), upper.end(),
                        [](Interval value) { return value.hi < target.lo; }))
            continue;
        if (centered_proof(box, [&](const auto &variables) {
                return quadratic_bounds(variables, upper_half, cap);
            }))
            continue;
        if (!bisect(box, {1.4, .7, 1., 1.05 * d.hi / S, 1.05 * d.hi / S}, pending)) {
            std::cerr << "Uncovered quadratic box after " << visited << " boxes";
            for (Interval coordinate : box)
                std::cerr << " [" << coordinate.lo << "," << coordinate.hi << "]/" << S;
            std::cerr << "\n";
            return false;
        }
    }
    std::cout << "Constant quadratic rule: " << visited << " boxes\n";
    return true;
}

int main() {
    if (!verify_near() || !verify_rest<false>() || !verify_pencil_near() || !verify_rest<true>() ||
        !verify_quadratic()) {
        std::cerr << "Certificate did not cover the entire domain\n";
        return 1;
    }
    std::cout << "Affine, pencil and constant quadratic deletion bounds verified\n";
}
