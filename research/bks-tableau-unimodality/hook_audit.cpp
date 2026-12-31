// Independent integer expansion for the four finite ranges of BKS 8.1.
// See HOOK-AUDIT.md. Each job fixes the first three rows, padding by zero.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#ifdef NDEBUG
#error "Keep assertions enabled"
#endif

using Shape = std::vector<int>;
using Word = std::uint64_t;
using Wide = __uint128_t;
template<int W> using Residue = std::array<Word, W>;

template<int W>
Residue<W> add(Residue<W> x, Residue<W> y) {
    Word carry = 0;
    for (int j = 0; j < W; ++j) {
        Wide w = Wide(x[j]) + y[j] + carry;
        x[j] = Word(w);
        carry = Word(w >> 64);
    }
    return x;
}

template<int W>
Residue<W> subtract(Residue<W> x, Residue<W> y) {
    Word borrow = 0;
    for (int j = 0; j < W; ++j) {
        Wide w = Wide(x[j]) - y[j] - borrow;
        x[j] = Word(w);
        borrow = Word(w >> 127);
    }
    return x;
}

struct Dip {
    Shape shape;
    int degree;
    Shape indices;
};

struct Counts {
    std::uint64_t shapes = 0, signs = 0;
    std::vector<Dip> dips;
};

// Work directly with all hooks of the diagram and the factors 1 through n.
// Alternate positive and negative exponents are unnecessary in modular arithmetic.
template<int W>
void expand(int n, const Shape& a, std::vector<Residue<W>>& c, Counts& out) {
    int e[600], height[600] = {};
    std::fill(e + 1, e + n + 1, 1);
    ++e[1]; // multiply the normalized polynomial by 1-q
    int degree = n * (n + 1) / 2;
    for (int i = int(a.size()) - 1; i >= 0; --i) {
        for (int j = 0; j < a[i]; ++j) {
            int h = a[i] - j + height[j];
            --e[h];
            degree -= h;
            ++height[j];
        }
    }
    assert(degree >= 0);
    int stop = degree / 2;
    c.assign(stop + 1, {});
    c[0][0] = 1;
    for (int i = 1; i <= std::min(stop, n); ++i) {
        for (int j = 0; j < -e[i]; ++j) {
            // Division is a prefix sum along each residue class.
            for (int r = 0; r < i && r + i <= stop; ++r) {
                auto acc = c[r];
                for (int k = r + i; k <= stop; k += i) {
                    acc = add<W>(acc, c[k]);
                    c[k] = acc;
                }
            }
        }
        for (int j = 0; j < e[i]; ++j)
            for (int k = stop; k >= i; --k) c[k] = subtract<W>(c[k], c[k - i]);
    }
    ++out.shapes;
    out.signs += stop;
    Shape dips;
    for (int k = 1; k <= stop; ++k)
        if ((c[k].back() >> 63) != 0) dips.push_back(k);
    if (!dips.empty()) out.dips.push_back({a, degree, dips});
}

struct Job { int width, second, third; };

// Generate each orientation with width >= height directly, by total size.
std::vector<Job> jobs(const std::string& mode, int n) {
    std::vector<Job> result;
    for (int l = 1; l <= n; ++l) {
        int m = n - l;
        if (mode == "aft5" && (m < 5 || m > 6)) continue;
        if (mode == "aft7" && (m < 7 || m > 26)) continue;
        if (mode == "thin" && m < 27) continue;
        for (int b = (m > 0); b <= std::min(l, m); ++b) {
            int r = m - b;
            if (mode == "thin" && r > 4) continue;
            if (b > 0 && (l < 2 || r > b * (l - 2))) continue;
            for (int d = (r > 0); d <= std::min(b, r); ++d) {
                if (d > 0 && (l < 3 || r - d > d * (l - 3))) continue;
                result.push_back({l, b, d});
            }
        }
    }
    return result;
}

template<int W>
void check(const std::string& mode, int n) {
    auto work = jobs(mode, n);
    Counts total;
#pragma omp parallel
    {
        Counts local;
        std::vector<Residue<W>> coefficients;
#pragma omp for schedule(dynamic)
        for (int i = 0; i < int(work.size()); ++i) {
            auto [l, b, d] = work[i];
            Shape a{l};
            if (b) a.push_back(b);
            if (d) a.push_back(d);
            auto visit = [&](auto&& self, int rest) -> void {
                if (!rest) {
                    expand<W>(n, a, coefficients, local);
                    return;
                }
                int rows = l - int(a.size());
                assert(rows > 0);
                for (int x = (rest + rows - 1) / rows; x <= std::min(a.back(), rest); ++x) {
                    a.push_back(x);
                    self(self, rest - x);
                    a.pop_back();
                }
            };
            visit(visit, n - l - b - d);
        }
#pragma omp critical
        {
            total.shapes += local.shapes;
            total.signs += local.signs;
            total.dips.insert(total.dips.end(), local.dips.begin(), local.dips.end());
        }
    }
    std::sort(total.dips.begin(), total.dips.end(),
              [](const Dip& a, const Dip& b) { return a.shape < b.shape; });
    for (const auto& d : total.dips) {
        std::printf("dip %d", d.degree);
        for (int x : d.shape) std::printf(" %d", x);
        std::printf(" |");
        for (int i : d.indices) std::printf(" %d", i);
        std::putchar('\n');
    }
    std::printf("%s %d %llu %llu %zu\n", mode.c_str(), n,
                (unsigned long long)total.shapes, (unsigned long long)total.signs, total.dips.size());
    std::fflush(stdout);
}

// A test of multiple consecutive divisions, long carries and signed output.
// The two coefficients can also be computed by hook_audit.py using Python integers.
template<int W>
void smoke() {
    Counts out;
    std::vector<Residue<W>> c;
    expand<W>(50, {8,7,7,7,6,6,5,4}, c, out);
    assert(out.dips.empty() && c.size() == 468 && c[2][0] == 8);
    Residue<W> value = {0x4c26ece7643229c1ULL, 0x6b};
    assert(c[252] == value);
    expand<W>(8, {4,4}, c, out);
    assert(out.dips.size() == 1 && out.dips[0].indices == Shape({1,5}));
}

int main(int argc, char** argv) {
    smoke<4>();
    smoke<6>();
    if (argc != 4) return 2;
    std::string mode = argv[1];
    int lo = std::atoi(argv[2]), hi = std::atoi(argv[3]);
    if (lo > hi || !((mode == "small" && lo >= 1 && hi <= 80) ||
                     (mode == "aft5" && lo >= 81 && hi <= 599) ||
                     (mode == "aft7" && lo >= 81 && hi <= 299) ||
                     (mode == "thin" && lo >= 81 && hi <= 339))) return 2;
    for (int n = lo; n <= hi; ++n) {
        if (mode == "thin") check<6>(mode, n);
        else check<4>(mode, n);
    }
    return 0;
}
