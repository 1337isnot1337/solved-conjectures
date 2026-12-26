// At least seven crossing or six internal colours. See the two-team notes.
// The 1,800 groupings follow Krystian Boruszewski's two-team construction.
#include <array>
#include <bit>
#include <bitset>
#include <iostream>
#include <stdexcept>

namespace {
using Layouts = std::bitset<1800>;
using Matching = std::array<int,16>;
constexpr int red = 3 + (63<<4);  // 0,1,4,...,9
constexpr Matching exposed{10,2,1,4,3,11,12,13,14,15,0,5,6,7,8,9};
Layouts sealed[65536], already;
long long checked;

void require(bool ok) {
    if (!ok) throw std::logic_error("two-team check failed");
}

// A layout consists of the root, the fixed triple, three red pairs with
// distinct blue points, and one blue triple. Order red pairs by least point.
void prepare() {
    int n = 0;
    for (int x = 0; x < 64; ++x) if ((x&1) && std::popcount(unsigned(x)) == 2) {
        int rest = 63 ^ x;
        for (int y = 0; y < 64; ++y) {
            if ((x&y) || !(y & (rest & -rest)) || std::popcount(unsigned(y)) != 2) continue;
            for (int i = 1; i < 64; i *= 2)
                for (int j = 1; j < 64; j *= 2)
                    for (int k = 1; k < 64; k *= 2) if (i != j && i != k && j != k) {
                        int blocks[] = {1,14,16*x + 1024*i,16*y + 1024*j,
                                        16*(rest^y) + 1024*k,1024*(63^i^j^k)};
                        for (int a : blocks) for (int b : blocks)
                            if (a < b) sealed[a|b].set(n);
                        ++n;
                    }
        }
    }
    require(n == 1800);
}

// A closed union of two blocks consists of two or three matching edges.
Layouts losses(const Matching& f) {
    int edges[8], n = 0;
    for (int i = 0; i < 16; ++i) if (i < f[i])
        edges[n++] = (1<<i) | (1<<f[i]);
    require(n == 8);
    Layouts lost;
    for (int i = 0; i < 8; ++i)
        for (int j = 0; j < i; ++j) {
            int pair = edges[i] | edges[j];
            if (pair & 1) lost |= sealed[pair];
            else for (int k = 0; k < j; ++k)
                if (!(edges[k]&1)) lost |= sealed[pair | edges[k]];
        }
    return lost;
}

// Number of edges inside red, mask of quartet endpoints paired together,
// mask of quartet endpoints matched across, maximum newly lost layouts.
struct Row { int r, q, s, limit, count = 0, maximum = 0; };
Row rows[] = {
    {4,0,0,88}, {4,12,0,180}, {0,0,15,60}, {0,5,15,0}, {0,9,15,0}, {0,10,15,300},
    {3,5,5,88}, {3,3,0,88}, {3,3,8,88}, {3,0,2,150}, {3,0,10,88},
    {3,0,0,168}, {3,0,8,128},
    {1,3,4,0}, {1,3,8,0}, {1,0,7,128}, {1,0,11,128},
    {1,10,11,244}, {1,10,15,384}, {1,0,15,218}, {1,5,15,144}, {1,9,15,144}, {1,3,12,144}
};

void test(const Matching& f) {
    ++checked;
    int r = 0, q = 0, s = 0;
    for (int i = 0; i < 16; ++i) {
        int j = f[i];
        bool a = red & (1<<i), b = red & (1<<j);
        r += i < j && a && b;
        if (i < 4) {
            if (j < 4) q |= 1<<i;
            if (a != b) s |= 1<<i;
        }
    }
    for (auto& row : rows) if (r == row.r && q == row.q && s == row.s) {
        ++row.count;
        int cost = int((losses(f) & ~already).count());
        if (cost > row.maximum) row.maximum = cost;
    }
}

void enumerate(Matching& f, unsigned available) {
    if (!available) return test(f);
    int i = std::countr_zero(available);
    available ^= 1u << i;
    for (unsigned choice = available; choice; choice &= choice-1) {
        int j = std::countr_zero(choice);
        if (exposed[i] == j) continue;
        f[i] = j;
        f[j] = i;
        enumerate(f, available ^ (1u<<j));
    }
}
} // namespace

int main() {
    prepare();
    already = losses(exposed);
    require(already.count() == 300);
    Matching f{};
    enumerate(f, 65535);
    require(checked == 1190672);
    std::cout << "disjoint matchings " << checked << '\n';
    for (auto row : rows) {
        require(row.count > 0 && row.maximum == row.limit);
        std::cout << row.r << ' ' << row.q << ' ' << row.s << ' '
                  << row.count << ' ' << row.maximum << '\n';
    }
}
