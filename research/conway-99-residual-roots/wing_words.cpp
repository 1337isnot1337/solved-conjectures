// Enumerate the two distinguished sites in one wing. See wing_rank.py.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>

using Word = std::array<int, 24>;

struct Cycle {
    int start, length;
    std::vector<Word> solutions;

    void solve(const Word& source) {
        solutions.clear();
        // The cyclic order is Y0 Y1 Z1 Z2 Y2 Y3 ... Z_last Z0.
        for (int x = 0; x < 7; ++x) for (int y = 0; y < 7; ++y) {
            int p = x, q = y;
            Word z{};
            for (int i = 0; i < length; ++i) {
                int site = start + ((i+1)/2)%(length/2) + (i/2)%2*12;
                z[site] = q;
                int r = (3*q + 14 - p - source[site])%7;
                p = q;
                q = r;
            }
            if (p == x && q == y) solutions.push_back(z);
        }
    }
};

static std::vector<Cycle> cycles;
static int a, b, c, d, beta;
static Word w;

static void collect(size_t i) {
    if (i < cycles.size()) {
        const auto& cyc = cycles[i];
        for (const auto& z : cyc.solutions) {
            for (int j = cyc.start; j < cyc.start+cyc.length/2; ++j) {
                w[j] = z[j];
                w[j+12] = z[j+12];
            }
            collect(i+1);
        }
        return;
    }
    if ((w[a]+w[12+c]+beta)%7 != 3 || (w[b]+w[12+d]+22-3*beta)%7) return;
    std::array<int, 7> freq{};
    for (int j = 0; j < 12; ++j) {
        if (j != a && j != b) ++freq[w[j]];
        if (j != c && j != d) --freq[(7-w[12+j])%7];
    }
    for (int n : freq) if (n) return;
    for (const auto& cyc : cycles) std::cout << cyc.length/4;
    std::cout << ' ' << beta << ' ' << a << ' ' << b << ' ' << c << ' ' << d << ' ';
    for (int v : w) std::cout << v;
    std::cout << '\n';
}

static void enumerate() {
    for (beta = 0; beta < 7; ++beta)
    for (a = 0; a < 12; ++a) for (b = 0; b < 12; ++b) if (b != a)
    for (c = 0; c < 12; ++c) for (d = 0; d < 12; ++d) if (d != c) {
        Word source{};
        source[a] = source[c+12] = 1;
        source[b] = source[d+12] = beta;
        bool ok = true;
        for (auto& cyc : cycles) {
            cyc.solve(source);
            if (cyc.solutions.empty()) { ok = false; break; }
        }
        if (ok) collect(0);
    }
}

static void partitions(int left, int cap) {
    if (!left) { enumerate(); return; }
    for (int m = std::min(left, cap); m > 0; --m) {
        cycles.push_back({12-2*left, 4*m, {}});
        partitions(left-m, m);
        cycles.pop_back();
    }
}

int main() {
    partitions(6, 6);
}
