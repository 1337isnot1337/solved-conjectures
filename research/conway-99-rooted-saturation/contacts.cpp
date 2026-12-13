// Given a cross block, list possible (u, Du) passing the self identities.
// Each side of u has t=1 or 2 ones. Each side of Du has weight 2t.
#include <algorithm>
#include <array>
#include <cstdio>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using ll = long long;
using Matrix = array<array<ll, 24>, 24>;
Matrix power[21];

void prepare(const string& code) {
    Matrix& a = power[1];
    a = {};
    for (int i = 0; i < 24; ++i) {
        power[0][i][i] = 1;
        a[i][i] = 2;
        a[i][i^1] = 1;
    }
    for (int i = 0; i < 12; ++i)
        for (int j = 0; j < 12; ++j)
            a[i][12+j] = a[12+j][i] = code[12*i+j] - '0';
    for (int k = 2; k <= 20; ++k) {
        power[k] = {};
        for (int i = 0; i < 24; ++i)
            for (int j = 0; j < 24; ++j)
                for (int b = 0; b < 24; ++b)
                    power[k][i][j] += a[i][b]*power[k-1][b][j];
    }
}

template<int n>
struct Word {
    array<int, n> pos{};
    int support = 0, twice = 0;
    ll norm[21]{};

    ll bilinear(int k, const Word& y) const {
        ll value = 0;
        for (int i : pos)
            for (int j : y.pos) value += power[k][i][j];
        return value;
    }
    void measure() {
        for (int i : pos) {
            twice |= support & (1 << i);
            support |= 1 << i;
        }
        for (int k = 1; k <= 20; ++k) norm[k] = bilinear(k, *this);
    }
    void show() const {
        for (int i : pos) printf(" %d", i);
    }
};

// Nondecreasing lists in one half, using each position at most twice.
template<int n>
void build(vector<Word<n>>& out, Word<n> v, int count, int lo, int hi) {
    if (count == n) {
        v.measure();
        out.push_back(v);
        return;
    }
    for (int i = lo; i < hi; ++i) {
        if (count >= 2 && v.pos[count-2] == i) continue;
        v.pos[count] = i;
        build(out, v, count+1, i, hi);
    }
}

template<int t>
void contacts() {
    using W = Word<2*t>;
    vector<W> images[2];
    vector<Word<t>> labels[2];
    for (int i : {0, 1}) {
        build(images[i], W{}, 0, 12*i, 12*i+12);
        build(labels[i], Word<t>{}, 0, 12*i, 12*i+12);
        if (t == 2) {
            auto& a = labels[i];
            a.erase(remove_if(a.begin(), a.end(), [](const Word<t>& v) {
                return v.pos.front()/2 == v.pos.back()/2;
            }), a.end());
        }
    }

    // Score of one half of z for the m=0 identity is
    // ||z_half||^2 + z_half.u = 2t + 2 (# doubled) + (# overlaps).
    vector<const W*> group[2][3*t+1];
    for (const auto& x : labels[0]) for (const auto& y : labels[1]) {
        W u{};
        copy(x.pos.begin(), x.pos.end(), u.pos.begin());
        copy(y.pos.begin(), y.pos.end(), u.pos.begin()+t);
        u.measure();
        if (t == 1 && u.norm[1] > 6) continue;
        for (int i : {0, 1}) {
            for (auto& v : group[i]) v.clear();
            for (const W& z : images[i]) {
                if (z.twice & u.support) continue;
                int score = 2*__builtin_popcount(z.twice)
                            + __builtin_popcount(z.support & u.support);
                group[i][score].push_back(&z);
            }
        }
        for (int i = 0; i <= 3*t; ++i) {
            int j = int(u.norm[1]) - 4*t - i;
            if (j < 0 || j > 3*t) continue;
            for (const W* a : group[0][i]) {
                ll remainder = u.norm[2] - a->norm[1] - a->bilinear(1, u);
                for (const W* b : group[1][j]) {
                    if (remainder != b->norm[1] + b->bilinear(1, u)
                            + 2*a->bilinear(1, *b)) continue;
                    int k = 2;
                    for (; k <= 19; ++k) {
                        ll total = a->norm[k] + b->norm[k] + a->bilinear(k, u)
                                   + b->bilinear(k, u) + 2*a->bilinear(k, *b);
                        if (total != u.norm[k+1]) break;
                    }
                    if (k == 20) {
                        u.show();
                        a->show();
                        b->show();
                        putchar('\n');
                    }
                }
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc != 3 || string(argv[2]).size() != 144) return 1;
    prepare(argv[2]);
    if (string(argv[1]) == "1") contacts<1>();
    else if (string(argv[1]) == "2") contacts<2>();
    else return 1;
    return ferror(stdout);
}
