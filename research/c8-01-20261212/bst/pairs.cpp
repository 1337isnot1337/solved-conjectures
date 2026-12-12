// Exact small-degree and two-small-tail computation for Alexandersson's question.
// g++ -std=c++20 -O2 -Wall -Wextra -Werror pairs.cpp -o pairs
#include <algorithm>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Shape = std::vector<int>;
using Int = __int128_t;
constexpr int last = 180;
constexpr int tail = 12;

Int add(Int a, Int b) {
    Int c;
    if (__builtin_add_overflow(a, b, &c)) throw std::overflow_error("addition");
    return c;
}

Int mul(Int a, Int b) {
    Int c;
    if (__builtin_mul_overflow(a, b, &c)) throw std::overflow_error("multiplication");
    return c;
}

struct Degree {
    std::vector<Shape> shapes;
    std::vector<int> defect;
    std::map<Shape, int> index;
    std::vector<Int> f;
    std::vector<std::vector<Int>> coefficients;
} layer[last + 1];

void generate(int n, int rest, Shape& p) {
    Degree& t = layer[n];
    if (rest) {
        int top = p.empty() ? n : std::min(p.back(), rest);
        int bottom = p.empty() && n > 21 ? n - tail : 1;
        for (int a = top; a >= bottom; --a) {
            p.push_back(a);
            generate(n, rest - a, p);
            p.pop_back();
        }
    } else {
        t.shapes.push_back(p);
        if (n > 21) {
            Shape q(p[0]);
            for (int a : p)
                for (int i = 0; i < a; ++i) ++q[i];
            t.shapes.push_back(q);
        }
    }
}

void initialize(int n) {
    Degree& t = layer[n];
    Shape p;
    generate(n, n, p);
    auto d = [n](const Shape& a) {
        return n == 0 ? 0 : n - std::max(a.front(), int(a.size()));
    };
    auto less = [&](const Shape& a, const Shape& b) {
        return d(a) == d(b) ? a < b : d(a) < d(b);
    };
    auto& shapes = t.shapes;
    std::sort(shapes.begin(), shapes.end(), less);
    shapes.erase(std::unique(shapes.begin(), shapes.end()), shapes.end());
    for (const auto& a : shapes) {
        t.index.emplace(a, t.defect.size());
        t.defect.push_back(d(a));
    }
    t.f.resize(shapes.size());
    for (int u : t.defect) {
        // Through 21 keep all pairs. At 22..53 also retain the square d,r <= 8.
        int cap = n <= 21 ? n : tail - u;
        if (n <= 53 && u <= 8) cap = std::max(cap, 8);
        auto end = std::upper_bound(t.defect.begin(), t.defect.end(), cap);
        t.coefficients.emplace_back(end - t.defect.begin());
    }
}

// Move one beta number left by k sites, recording the sign of the reordering.
using Moves = std::vector<std::pair<int, int>>;
Moves remove(const Shape& p, int k, const Degree& previous) {
    int len = p.size();
    Moves moves;
    for (int i = 0; i < len; ++i) {
        int x = p[i] - i - k;
        if (x < 1 - len) break;
        int h = i;
        while (h + 1 < len && p[h + 1] - h - 1 > x) ++h;
        if (h + 1 < len && p[h + 1] - h - 1 == x) continue;
        Shape q = p;
        for (int j = i; j < h; ++j) q[j] = p[j + 1] - 1;
        q[h] = x + h;
        while (!q.empty() && q.back() == 0) q.pop_back();
        moves.emplace_back(previous.index.at(q), (h - i) % 2 ? -1 : 1);
    }
    return moves;
}

void update(int n, int k) {
    Degree& t = layer[n];
    const Degree& prev = layer[n-k];
    std::vector<Moves> moves;
    for (const auto& p : t.shapes) moves.push_back(remove(p, k, prev));
    for (size_t i = 0; i < moves.size(); ++i) {
        auto& row = t.coefficients[i];
        for (auto a : moves[i]) {
            if (k == 1) t.f[i] = add(t.f[i], prev.f.at(a.first));
            const auto& old = prev.coefficients.at(a.first);
            for (size_t j = 0; j < row.size(); ++j) {
                for (auto [b, sign] : moves[j])
                    row[j] = add(row[j], mul(sign, old.at(b)));
            }
        }
    }
}

int main() {
    for (int n = 0; n <= last; ++n) initialize(n);
    layer[0].f[0] = layer[0].coefficients[0][0] = 1;
    for (int k = last; k >= 1; --k) {
        update(k, k);
        for (int n = 2*k; n <= last; ++n) update(n, k);
    }
    size_t count = 0;
    int failures = 0;
    for (int n = 1; n <= last; ++n) {
        const Degree& t = layer[n];
        long double m = 1e20L;
        for (size_t i = 0; i < t.shapes.size(); ++i) {
            const auto& row = t.coefficients[i];
            for (size_t j = 0; j < row.size(); ++j) {
                Int denom = mul(t.f[i], t.f[j]);
                if (denom <= 0 || row[j] < 0) throw std::runtime_error("sign");
                if (n >= 21 && mul(3, row[j]) < mul(2, denom)) ++failures;
                m = std::min(m, (long double)row[j] / denom);
                ++count;
            }
        }
        if (n < 30 || n % 10 == 0 || (n >= 21 && m < 0.67))
            std::cout << n << " " << t.shapes.size() << " " << (double)m << "\n";
    }
    std::cout << count << " pairs, " << failures << " failures\n";
    return failures != 0;
}
