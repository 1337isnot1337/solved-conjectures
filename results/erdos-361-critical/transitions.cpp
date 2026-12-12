// Interval proof for TRANSITIONS.md. Build with c++ -O2 -std=c++17.
// The only successful exit requires every closed interval to be excluded.
#include <algorithm>
#include <array>
#include <cstdint>
#include <initializer_list>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using I = std::int64_t;
constexpr I scale = 5544000;
I cap, target, rem;
std::vector<std::pair<I, I>> holes;

void gapinsert(I b, I e) {
    for (I i = 1; i <= 12; ++i) {
        holes.push_back({(b + i - 1) / i, e / i});
    }
    std::sort(holes.begin(), holes.end());
}

constexpr int layers = 10, cutoff = 80;
using Vector = std::array<I, layers>;
using Table = std::array<std::array<I, cutoff>, layers>;

struct Row {
    Vector c;
    I length;
};

void require(bool condition) {
    if (!condition) {
        throw std::runtime_error("certificate failed");
    }
}

// The numerator is nonnegative except in the propagation of lower bounds.
// Signed division rounds a negative quotient toward zero.
I ceil_div(I n, I d) {
    require(d > 0);
    return n > 0 ? (n + d - 1) / d : n / d;
}

I phi(I t, I y, I g = 1) {
    const I j = ceil_div(t, y);
    return ceil_div(2 * j * y - t, g * j * (j + 1));
}

I other(I y) { return phi(rem, y, 8); }

bool exceptional[cutoff][cutoff] = {};

void periods() {
    for (int d = 8; d < cutoff; ++d) {
        for (int p = 1; p < d; ++p) {
            for (int h = 3; h <= p; ++h) {
                if (d % h == 0 && 420 % (d / h) && h * ((p + 2) / h) <= p) {
                    exceptional[d][p] = true;
                }
            }
        }
    }
}

std::vector<int> divs[cutoff];

I full(int d) { return d <= 9 ? 3 : d <= 13 ? 4 : d <= 17 ? 5 : d <= 19 ? 6 : 0; }

struct Box {
    I a, b, top; // a lower bound on the minimum, b <= modulus <= top
    int n;
    Vector y{}, span{}, window{}, upper{};
    std::vector<Row> rows;
    int nodes = 0;

    // Length left after deleting the initial segment and the known gaps.
    I allowed(I l, I r) const {
        I cur = std::max(a, l), length = 0;
        for (auto [v, w] : holes) {
            if (v < w && w > cur && v < r) {
                length += std::max<I>(0, v - cur);
                cur = w;
            }
        }
        return length + std::max<I>(0, r - cur);
    }

    // Select a finite menu. Every selected row meets the budget
    // for every modulus in [b,top]. Exhaustiveness is unnecessary.
    void generate(int i, I remaining, I j, Vector c) {
        if (i == n) {
            require(n >= 2);
            if (j >= 4 && (remaining < y[n - 1] || j == 8 ||
                           (c[n - 1] == 0 && remaining < y.at(n - 2)))) {
                rows.push_back({c, j});
            }
            return;
        }
        I limit = std::min<I>({i ? 6 : 3, remaining / y[i], 8 - j});
        for (I k = 0; k <= limit; ++k) {
            c[i] = k;
            generate(i + 1, remaining - k * y[i], j + k, c);
        }
    }

    // Lower bounds on support size minus one, for an active summand.
    void support(int i, I low, I mass, Vector &slope, Table &p) const {
        I w = std::max<I>(1, window[i]), s = std::max<I>(1, span[i]);
        require(low <= window[i] && mass <= span[i]);
        slope[i] = std::max(low * scale / w, mass * scale / s);

        // Uniform bound from paired prefixes, with all possible periods.
        I sl = 2 * mass * scale / y[i] - scale / 40;
        for (int d = 8; d < 40; ++d) {
            if (420 % d) {
                sl = std::min(sl, (2 * d * mass / y[i]) * scale / d);
            }
        }
        slope[i] = std::max(slope[i], sl);
        for (int d = 8; d < cutoff; ++d) {
            if (420 % d == 0) {
                continue;
            }
            I v = std::max(low * d / w, mass * d / s);
            if (!i) {
                v = std::max(v, full(d));
            }
            I m = 2 * mass * d / y[i] - 1;
            for (int e : divs[d]) {
                m = std::min(m, (d / e) * (2 * mass * e / y[i]));
            }
            v = std::max(v, m);
            if (mass > 0 && mass >= other(y[i])) {
                v = std::max<I>(v, 1);
            }
            I loss = std::max(2 * a, std::min(rem, y[i]));
            while (v < d && !exceptional[d][v] && mass > 0 &&
                   (2 + v) * y[i] - loss <= 2 * mass * d) {
                ++v;
            }
            // If the active window is dense enough, take j copies and pad by b.
            while (v < d && low > 0) {
                I missing = (v + 1) * top - d * low;
                require(missing >= 0);
                if (v == 0 || 2 * missing >= b) {
                    break;
                }
                I j = ceil_div(d - 1, v);
                for (int e : divs[d]) {
                    I m = std::max(v / (d / e), low * e / top);
                    if (!m) {
                        j = 10000;
                        break;
                    }
                    j = std::max(j, ceil_div(e - 1, m));
                }
                j = std::max<I>(j, b / (b - 2 * missing) + 1);
                if (j >= 30 || j * (y[i] - b + missing) >= target) {
                    break;
                }
                ++v;
            }
            p[i][d] = v;
        }
    }

    // Smallest order of a possible obstruction, or zero if none.
    int obstruction(const Row &row, I ratio, const Table &p) const {
        if (row.c[0] >= 3) {
            return 0;
        }

        for (int d = 8; d < cutoff; ++d) {
            if ((ratio - scale) * d > (row.length - 2) * scale) {
                return 0;
            }
            if (420 % d == 0) {
                continue;
            }
            I need = 2;
            for (int i = 0; i < n && need <= d; ++i) {
                need += row.c[i] * p[i][d];
            }
            if (need <= d) {
                I nonzero = 0;
                for (int i = n - 1; i >= 0; --i) {
                    if (row.c[i] && p[i][d] >= 1) {
                        for (int j = 0; j <= i; ++j) {
                            nonzero += row.c[j];
                        }
                        break;
                    }
                }
                if (d == 8 && nonzero >= 4) {
                    continue;
                }
                if (d == 9 && nonzero >= 6) {
                    continue;
                }
                return d;
            }
        }
        return (ratio - scale) * cutoff > (row.length - 2) * scale ? 0 : cutoff;
    }

    // A positive lower bound is strict. A zero lower bound is inclusive.
    bool exclude(Vector lo, Vector hi, int depth) {
        require(++nodes <= 50000 && depth <= 160);
        for (int rep = 0; rep < 5; ++rep) {
            for (int i = n - 2; i >= 0; --i) {
                lo[i] = std::max(lo[i], lo[i + 1]);
            }
            for (int i = 1; i < n; ++i) {
                hi[i] = std::min(hi[i], hi[i - 1]);
            }
            I low = 0, high = 0;
            for (int i = 0; i < n; ++i) {
                if (hi[i] < lo[i] || (hi[i] == lo[i] && lo[i])) {
                    return true;
                }
                low += lo[i];
                high += hi[i];
            }
            if (high <= scale) {
                return true;
            }
            const Vector before = lo, after = hi;
            Table p{};
            Vector slope{};
            I rest = scale;
            for (int i = 0; i < n; ++i) {
                I mass = std::max(low, rest);
                if (mass > 0 && mass >= upper[i]) {
                    return true;
                }
                support(i, before[i], mass, slope, p);
                low -= before[i];
                rest -= after[i];
                hi[i] = std::min(hi[i], upper[i] - low);
                lo[i] = std::max(lo[i], scale - high + after[i]);
            }

            for (const auto &row : rows) {
                const auto &c = row.c;
                I z = 0, ratio = 0, largest = 0;
                for (int i = 0; i < n; ++i) {
                    z += c[i] * before[i];
                    ratio += c[i] * slope[i];
                    largest += c[i] * after[i];
                }
                if (largest <= top) {
                    continue;
                }
                int bad = obstruction(row, ratio, p);
                I bound = top;
                if (bad) {
                    bound += ceil_div((row.length - 2) * top, bad);
                }
                if (z >= bound) {
                    return true;
                }

                // Use R_j >= R_i for contiguous groups ending at i.
                for (int i = 0; i < n; ++i) {
                    if (c[i]) {
                        I slack = bound - z, weight = 0;
                        for (int j = i; j >= 0; --j) {
                            if (c[j]) {
                                slack += c[j] * before[j];
                                weight += c[j];
                                hi[i] = std::min(hi[i], ceil_div(slack, weight));
                            }
                        }
                    }
                }
                // Subtract k times the strict inequality sum R_i > 1.
                for (I k = 1; k <= 2; ++k) {
                    I slack = bound - k * scale;
                    for (int i = 0; i < n; ++i) {
                        slack -= (c[i] - k) * (c[i] > k ? before[i] : after[i]);
                    }
                    if (slack <= 0) {
                        return true;
                    }
                    for (int i = 0; i < n; ++i) {
                        if (c[i] > k) {
                            hi[i] = std::min(hi[i], before[i] + ceil_div(slack, c[i] - k));
                        }
                        if (c[i] < k) {
                            lo[i] = std::max(lo[i], after[i] - ceil_div(slack, k - c[i]));
                        }
                    }
                }
            }
            if (lo == before && hi == after) {
                break;
            }
        }
        int t = 0;
        for (int i = 0; i < n; ++i) {
            if (hi[i] < lo[i] || (hi[i] == lo[i] && lo[i])) {
                return true;
            }
            if (hi[i] - lo[i] > hi[t] - lo[t]) {
                t = i;
            }
        }
        if (hi[t] - lo[t] < 2) {
            return false;
        }
        Vector half = lo;
        half[t] = (lo[t] + hi[t]) / 2;
        if (!exclude(half, hi, depth + 1)) {
            return false;
        }
        hi[t] = half[t];
        return exclude(lo, hi, depth + 1);
    }

    int check() {
        require(0 <= a && a <= b && b < top && top <= 3 * scale);
        n = int(ceil_div(cap - a, b));
        require(2 <= n && n <= layers);
        Vector hi{};
        for (int i = 0; i < n; ++i) {
            y[i] = cap - i * b;
            span[i] = allowed(a, y[i]);
            window[i] = std::min(top, allowed(cap - (i + 1) * top, y[i]));
            hi[i] = std::min(window[i], ceil_div(top, 3));
            upper[i] = std::min(span[i], std::max(phi(target, y[i]), other(y[i])));
            for (int j = 3; j <= 20; ++j) {
                upper[i] =
                    std::min(upper[i], std::max(y[i] - target / j, ceil_div(target, j) - a));
            }
            for (auto [v, w] : holes) {
                if (v > 0 && v < y[i]) {
                    upper[i] = std::min(upper[i],
                                        std::max(phi(target, v), other(v)) + allowed(v, y[i]));
                }
            }
        }
        generate(0, target + b, 0, {});
        require(exclude({}, hi, 0));
        return nodes;
    }
};

void init() {
    periods();
    for (int d = 8; d < cutoff; ++d) {
        for (int e = 8; e < d; ++e) {
            if (420 % e && d % e == 0) {
                divs[d].push_back(e);
            }
        }
    }
}

// Right endpoint and multiplier. Zero selects any member, -1 a known gap.
using Piece = std::pair<I, int>;

void verify(I start, I end, I minimum, std::initializer_list<Piece> pieces) {
    I count = 0, skipped = 0;
    I lower = start;
    for (auto [higher, k] : pieces) {
        require(lower < higher && higher <= end);
        if (k < 0) {
            // An earlier excluded interval or one of its inverse dilates.
            require(minimum == -1 && k == -1);
            bool previous = false;
            for (auto [l, u] : holes) {
                if (l <= lower && higher <= u) {
                    previous = true;
                }
            }
            require(previous);
            ++skipped;
        } else {
            Box z{};
            auto saved = holes;
            if (k == 0) {
                require(minimum >= 0);
                z.a = minimum;
                z.b = lower;
                z.top = higher;
            } else {
                require(minimum == -1 && k <= 12);
                z.a = lower;
                z.b = k * lower;
                z.top = k * higher;
                // Subtract copies of the least member from known gaps.
                for (auto [l, u] : saved) {
                    for (I j = 1; j <= 10 && l > j * lower; ++j) {
                        if (l - j * lower < u - j * higher) {
                            holes.push_back({l - j * lower, u - j * higher});
                        }
                    }
                }
                std::sort(holes.begin(), holes.end());
            }
            count += z.check();
            holes.swap(saved);
        }
        lower = higher;
    }
    require(lower == end);
    std::cout << start << " to " << end << " in " << pieces.size() << " intervals, " << skipped
              << " previously excluded, " << count << " boxes\n";
    if (minimum >= 0) {
        gapinsert(start, end);
    }
}
} // namespace

int main() {
    init();
    std::cout.setf(std::ios::unitbuf);
    cap = 307 * scale / 55;
    target = 56 * scale / 3;
    rem = target - 3 * cap;
    // Cut II. A forbidden interval followed by an exhaustive check on the minimum.
    verify(4546080, 5987520, 0,
           {{4601520, 0}, {4656960, 0}, {4712400, 0}, {4767840, 0}, {4823280, 0}, {4878720, 0},
            {4934160, 0}, {4989600, 0}, {5017320, 0}, {5045040, 0}, {5058900, 0}, {5065830, 0},
            {5072760, 0}, {5076225, 0}, {5079690, 0}, {5086620, 0}, {5100480, 0}, {5211360, 0},
            {5322240, 0}, {5433120, 0}, {5544000, 0}, {5654880, 0}, {5710320, 0}, {5765760, 0},
            {5876640, 0}, {5987520, 0}});
    verify(1496880, 9240000, -1,
           {{1552320, 5},  {1607760, -1}, {1718640, -1}, {1829520, -1}, {1940400, -1},
            {1995840, -1}, {2051280, 3},  {2106720, 2},  {2162160, 2},  {2217600, 3},
            {2273040, 2},  {2383920, -1}, {2494800, -1}, {2605680, -1}, {2716560, -1},
            {2827440, -1}, {2938320, -1}, {3049200, 2},  {3104640, 2},  {3160080, 2},
            {3187800, 2},  {3215520, 2},  {3270960, 2},  {3326400, 2},  {3381840, 2},
            {3437280, 2},  {3492720, 2},  {3603600, 2},  {3714480, 1},  {3825360, 2},
            {3880800, 2},  {3936240, 1},  {3991680, 1},  {4047120, 1},  {4102560, 1},
            {4158000, 1},  {4268880, 1},  {4379760, 1},  {4490640, 1},  {4601520, 1},
            {4712400, -1}, {4823280, -1}, {4934160, -1}, {5045040, -1}, {5155920, -1},
            {5266800, -1}, {5377680, -1}, {5488560, -1}, {5599440, -1}, {5710320, -1},
            {5821200, -1}, {5932080, -1}, {6042960, 1},  {6153840, 1},  {6264720, 1},
            {6375600, 1},  {6486480, 1},  {6597360, 1},  {6708240, 1},  {6819120, 1},
            {6930000, 1},  {7040880, 1},  {7151760, 1},  {7262640, 1},  {7373520, 1},
            {7484400, 1},  {7595280, 1},  {7706160, 1},  {7817040, 1},  {7927920, 1},
            {8038800, 1},  {8149680, 1},  {8260560, 1},  {8371440, 1},  {8482320, 1},
            {8593200, 1},  {8704080, 1},  {8814960, 1},  {8925840, 1},  {9036720, 1},
            {9147600, 1},  {9240000, 1}});
    holes.clear();
    cap = 67 * scale / 12;
    target = 55 * scale / 3;
    rem = target - 3 * cap;
    // Cut III. Prove four successive gaps, then bound the minimum.
    verify(5544000, 5821200, 0,
           {{5599440, 0},
            {5627160, 0},
            {5654880, 0},
            {5710320, 0},
            {5738040, 0},
            {5744970, 0},
            {5751900, 0},
            {5765760, 0},
            {5779620, 0},
            {5793480, 0},
            {5807340, 0},
            {5814270, 0},
            {5821200, 0}});
    verify(5322240, 5544000, 291060,
           {{5349960, 0},
            {5377680, 0},
            {5405400, 0},
            {5433120, 0},
            {5460840, 0},
            {5488560, 0},
            {5502420, 0},
            {5516280, 0},
            {5530140, 0},
            {5544000, 0}});
    verify(4435200, 5045040, 529200,
           {{4490640, 0}, {4546080, 0}, {4573800, 0}, {4601520, 0}, {4629240, 0}, {4656960, 0},
            {4670820, 0}, {4684680, 0}, {4712400, 0}, {4740120, 0}, {4753980, 0}, {4767840, 0},
            {4774770, 0}, {4781700, 0}, {4788630, 0}, {4795560, 0}, {4802490, 0}, {4809420, 0},
            {4823280, 0}, {4830210, 0}, {4837140, 0}, {4851000, 0}, {4878720, 0}, {4906440, 0},
            {4934160, 0}, {4961880, 0}, {4975740, 0}, {4989600, 0}, {5003460, 0}, {5010390, 0},
            {5017320, 0}, {5031180, 0}, {5038110, 0}, {5045040, 0}});
    verify(3769920, 4158000, 529200,
           {{3797640, 0}, {3825360, 0}, {3853080, 0}, {3880800, 0}, {3908520, 0}, {3936240, 0},
            {3963960, 0}, {3977820, 0}, {3991680, 0}, {4005540, 0}, {4019400, 0}, {4033260, 0},
            {4047120, 0}, {4060980, 0}, {4074840, 0}, {4088700, 0}, {4102560, 0}, {4116420, 0},
            {4130280, 0}, {4144140, 0}, {4158000, 0}});
    verify(560560, 7207200, -1,
           {{616000, -1},  {643720, -1},  {671440, -1},  {699160, -1},  {726880, -1},
            {733810, 5},   {740740, 5},   {754600, -1},  {782320, -1},  {837760, -1},
            {851620, 8},   {865480, 7},   {879340, 7},   {893200, 7},   {1004080, -1},
            {1031800, -1}, {1045660, 6},  {1052590, 4},  {1059520, 4},  {1066450, 6},
            {1073380, -1}, {1087240, -1}, {1101100, -1}, {1108030, -1}, {1114960, 6},
            {1225840, -1}, {1253560, -1}, {1267420, 4},  {1281280, -1}, {1336720, -1},
            {1364440, -1}, {1378300, -1}, {1392160, 4},  {1441440, -1}, {1455300, -1},
            {1469160, 4},  {1483020, 4},  {1496880, -1}, {1552320, -1}, {1663200, -1},
            {1690920, 4},  {1718640, 4},  {1732500, 4},  {1746360, 4},  {1753290, 4},
            {1760220, 3},  {1774080, 3},  {1829520, -1}, {1843380, -1}, {1857240, 3},
            {1884960, -1}, {1995840, -1}, {2051280, -1}, {2079000, -1}, {2106720, 2},
            {2120580, 3},  {2134440, 3},  {2148300, 3},  {2162160, 3},  {2189880, 3},
            {2203740, 3},  {2217600, 3},  {2328480, -1}, {2439360, -1}, {2494800, -1},
            {2522520, -1}, {2550240, 2},  {2577960, 3},  {2591820, 2},  {2605680, 2},
            {2612610, 2},  {2619540, 2},  {2623005, 2},  {2624737, 2},  {2626470, 2},
            {2627336, 2},  {2628202, 2},  {2629935, 2},  {2633400, 2},  {2647260, 2},
            {2654190, 2},  {2661120, 2},  {2772000, -1}, {2882880, -1}, {2910600, -1},
            {2924460, 2},  {2931390, 2},  {2938320, 2},  {2945250, 2},  {2952180, 2},
            {2966040, 2},  {2993760, 2},  {3049200, 2},  {3104640, 2},  {3132360, 2},
            {3160080, 2},  {3187800, 2},  {3201660, 2},  {3215520, 2},  {3229380, 2},
            {3243240, 2},  {3270960, 2},  {3298680, 2},  {3312540, 2},  {3326400, 2},
            {3381840, 2},  {3409560, 2},  {3437280, 2},  {3465000, 2},  {3492720, 2},
            {3506580, 2},  {3513510, 2},  {3520440, 2},  {3548160, 1},  {3603600, 1},
            {3631320, 1},  {3659040, 1},  {3686760, 1},  {3714480, 1},  {3769920, 1},
            {3880800, -1}, {3991680, -1}, {4102560, -1}, {4158000, -1}, {4213440, 1},
            {4241160, 1},  {4268880, 1},  {4296600, 1},  {4310460, 1},  {4324320, 1},
            {4338180, 1},  {4352040, 1},  {4365900, 1},  {4379760, 1},  {4393620, 1},
            {4407480, 1},  {4421340, 1},  {4435200, 1},  {4546080, -1}, {4656960, -1},
            {4767840, -1}, {4878720, -1}, {4989600, -1}, {5045040, -1}, {5100480, 1},
            {5155920, 1},  {5211360, 1},  {5266800, 1},  {5322240, 1},  {5433120, -1},
            {5544000, -1}, {5654880, -1}, {5765760, -1}, {5876640, 1},  {5987520, 1},
            {6098400, 1},  {6209280, 1},  {6320160, 1},  {6431040, 1},  {6541920, 1},
            {6652800, 1},  {6763680, 1},  {6874560, 1},  {6985440, 1},  {7096320, 1},
            {7207200, 1}});
    holes.clear();
    // Conditional gaps when the least member is at least 13/10.
    verify(7650720, 8648640, 7207200,
           {{7761600, 0},
            {7872480, 0},
            {7983360, 0},
            {8094240, 0},
            {8205120, 0},
            {8316000, 0},
            {8426880, 0},
            {8537760, 0},
            {8648640, 0}});
    verify(7428960, 8759520, 7207200,
           {{7539840, 0},
            {7650720, 0},
            {7761600, 0},
            {7872480, 0},
            {7983360, 0},
            {8094240, 0},
            {8205120, 0},
            {8316000, 0},
            {8426880, 0},
            {8537760, 0},
            {8648640, 0},
            {8759520, 0}});
    verify(8870400, 9036720, 7207200, {{8981280, 0}, {9036720, 0}});
    verify(7262640, 9092160, 7207200,
           {{7318080, 0}, {7373520, 0}, {7484400, 0}, {7595280, 0}, {7706160, 0}, {7817040, 0},
            {7927920, 0}, {8038800, 0}, {8149680, 0}, {8260560, 0}, {8371440, 0}, {8482320, 0},
            {8593200, 0}, {8704080, 0}, {8814960, 0}, {8842680, 0}, {8856540, 0}, {8870400, 0},
            {8925840, 0}, {9036720, 0}, {9092160, 0}});
    verify(7207200, 7262640, -1, {{7262640, 1}});
}
