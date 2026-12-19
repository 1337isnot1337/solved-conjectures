// Enumerate candidate supports and symbols up to permutations and mate swaps.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <iterator>
#include <vector>
using namespace std;

constexpr int n = 14;
using Edge = pair<int, int>;
using Shape = vector<Edge>;
using Signature = array<int,7>;
using Labels = array<int,n>;

// An edge numbering gives each anchor its set of incident edge numbers.
// Sort within and between axes. Equal records certify equivalent supports.
Signature key(const Shape &g, int &symmetries) {
    const int h = g.size();
    Labels degree{};
    for (auto [i,j] : g) {++degree[i]; ++degree[j];}
    auto mark = [&](int i){return degree[i]*8+degree[i^1];};
    map<Edge, vector<int>> groups;
    for (int i = 0; i < h; ++i) {
        auto [u,v] = g[i];
        int a = mark(u), b = mark(v);
        groups[{min(a,b),max(a,b)}].push_back(i);
    }
    Signature best;
    best.fill(1<<15);
    int count = 0;
    auto number = [&](auto &self, auto it, int k, Labels incidence) -> void {
        if (it != groups.end()) {
            auto &group = it->second;
            do {
                Labels next = incidence;
                int l = k;
                for (int e : group) {
                    auto [i,j] = g[e];
                    next[i] |= 1<<l;
                    next[j] |= 1<<l;
                    ++l;
                }
                self(self, std::next(it), l, next);
            } while (next_permutation(group.begin(), group.end()));
            return;
        }
        Signature record;
        for (int i = 0; i < 7; ++i) {
            int a = incidence[i*2], b = incidence[i*2+1];
            record[i] = max(a,b)*128+min(a,b);
        }
        sort(record.begin(), record.end());
        if (record < best) { best = record; count = 0; }
        if (record == best) ++count;
    };
    number(number, groups.begin(), 0, {});
    // Also allow swaps with the same incidence and permutations of equal axes.
    int run = 0, last = -1;
    for (int x : best) {
        run = x == last ? run+1 : 1;
        count *= run;
        if (x%128 == x/128) count *= 2;
        last = x;
    }
    symmetries = count;
    return best;
}

vector<Shape> grow(const vector<Shape> &old, int h) {
    vector<Shape> answer;
    map<Signature, int> seen;
    long long mass = 0, expected = 1;
    for (auto g : old) for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) {
        if (i/2 == j/2 || find(g.begin(), g.end(), Edge{i,j}) != g.end()) continue;
        g.emplace_back(i,j);
        int stabilizer;
        auto signature = key(g, stabilizer);
        auto [it, fresh] = seen.emplace(signature, stabilizer);
        assert(it->second == stabilizer && 645120%stabilizer == 0);
        if (fresh) {
            mass += 645120/stabilizer;
            answer.push_back(g);
        }
        g.pop_back();
    }
    for (int i=1;i<=h;++i) expected = expected*(85-i)/i;
    assert(mass == expected);
    cerr << "h " << h << " mass " << mass << " shapes " << answer.size() << endl;
    return answer;
}

using Counts = array<int,7>;
long long tested = 0, passed = 0;
void test(const Shape &g, const Counts &z, const Counts &twice) {
    ++tested;
    Labels incident{}, r{};
    int sum = 0, h = g.size();
    unsigned char Z[n][n] = {};
    unsigned char loss[7][7] = {};
    for (int a=0;a<h;++a) {
        auto [i,j] = g[a];
        int b = z[a];
        incident[i] += b;
        incident[j] += b;
        ++loss[i/2][b];
        ++loss[j/2][b];
        sum += b;
        Z[i][j] = Z[j][i] = 3*b;
    }
    for (int i=0;i<n;++i) r[i]=(3*incident[i]+incident[i^1]+42-sum)%7;
    // Star i requests this many nonzero neighbor sums of each residue.
    // An occurrence not supplied by a singleton needs at least two contacts.
    for (int i=0;i<n;++i) {
        Counts demand{};
        for (int j=0;j<n;++j) if (i/2 != j/2)
            ++demand[(Z[i][j]+14-r[i]-r[j])%7];
        int slack=0;
        for (int c=1;c<=6;++c) {
            int supply=twice[c]-loss[i/2][c];
            slack += supply-demand[c]-max(0,demand[c]-supply);
        }
        if (slack<0) return;
    }
    ++passed;
    for (int a=0; a<h; ++a)
        cout << char('A'+g[a].first) << char('A'+g[a].second) << z[a] << " ";
    cout << "\n";
}

int main() {
    vector<Shape> shapes(1);
    int words = 1;
    const int counts[] = {0, 0, 0, 0, 4, 0, 49, 1687};
    for (int h=1; h<=7; ++h) {
        shapes = grow(shapes,h);
        passed = tested = 0;
        for (int k=0; k<words; ++k) {
            Counts z{}, twice{};
            z[0] = 1;
            twice[1] = 2;
            int t = k;
            for (int a=1; a<h; ++a) {
                z[a] = 1+t%6;
                twice[z[a]] += 2;
                t /= 6;
            }
            for (auto const &g : shapes) test(g,z,twice);
        }
        cerr << tested << " tested, " << passed << " passed" << endl;
        assert(passed == counts[h]);
        words *= 6;
    }
}
