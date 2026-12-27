// Rebuild patterns.txt from the published six-point weight table (standard input).
// 1. Every zero-score coloring of six points with palettes in B.
// 2. Repeatedly delete a coloring F if for some point i and color c no seventh point w with color(iw)=c
//    keeps all six-point subcolorings on the current list.  Colorings are taken up to points and the six color symmetries of B.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
typedef unsigned long long Code; typedef __int128 Int;
static void need(bool ok, const char* what) { if (!ok) { printf("FAILED: %s\n", what); exit(1); } }
static bool allowed[6][6][6];
static int e(int i, int j) { if (i > j) swap(i, j); return j*(j-1)/2 + i; }
template<size_t n> static Code code(const array<int,n>& f) { Code z = 0; for (int x : f) z = 6*z + x; return z; }
typedef array<int,10> K5; typedef array<int,15> K6;

int main(int argc, char** argv) {
    set<set<int>> B; for (string w : {"012","013","014","023","025","045","124","125","135","234"}) B.insert({w[0]-'0', w[1]-'0', w[2]-'0'});
    for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) for (int c = 0; c < 6; c++) { set<int> s{a,b,c}; allowed[a][b][c] = s.size() < 3 || B.count(s); }
    vector<array<int,6>> hues; array<int,3> h{0,1,2}; do hues.push_back({h[0],h[1],h[2],h[0]+3,h[1]+3,h[2]+3}); while (next_permutation(h.begin(), h.end()));
    for (auto& g : hues) for (int a = 0; a < 6; a++) for (int b = 0; b < 6; b++) for (int c = 0; c < 6; c++) need(allowed[a][b][c] == allowed[g[a]][g[b]][g[c]], "color symmetry");

    // the table, spread over all relabelings
    struct Entry { int root; signed char point[5], hue[6]; };
    vector<array<array<Int,6>,5>> weight; vector<K5> roots; vector<Entry> entries; vector<int> at(60466176, -1);
    vector<array<int,5>> p5; array<int,5> p{0,1,2,3,4}; do p5.push_back(p); while (next_permutation(p.begin(), p.end()));
    string word;
    while (cin >> word) {
        need(word.size() == 10, "table word"); K5 f; for (int j = 0; j < 10; j++) f[j] = word[j]-'0';
        array<array<Int,6>,5> w; for (auto& row : w) { Int s = 0; for (Int& x : row) { string t; need(bool(cin >> t), "table entry"); bool neg = t[0] == '-'; x = 0; need(t.size() < 37, "entry size"); for (size_t k = neg; k < t.size(); k++) x = 10*x + (t[k]-'0'); if (neg) x = -x; s += x; } need(s == 0, "zero sum"); }
        int id = roots.size(); roots.push_back(f); weight.push_back(w);
        for (auto& q : p5) for (auto& g : hues) {                       // new point a is old point q[a]
            K5 t; for (int b = 1; b < 5; b++) for (int a = 0; a < b; a++) t[e(a,b)] = g[f[e(q[a],q[b])]];
            Entry n; n.root = id; for (int a = 0; a < 5; a++) n.point[a] = q[a]; for (int c = 0; c < 6; c++) n.hue[g[c]] = c;
            Code z = code(t);
            if (at[z] < 0) { at[z] = entries.size(); entries.push_back(n); }
            else { const Entry& o = entries[at[z]]; need(o.root == id, "table roots distinct"); for (int a = 0; a < 5; a++) for (int c = 0; c < 6; c++) need(weight[id][o.point[a]][o.hue[c]] == w[n.point[a]][n.hue[c]], "table equivariant"); }
        }
    }
    printf("roots %zu labeled five-point colorings %zu\n", roots.size(), entries.size());
    // every allowed five-point coloring is in the table
    { long n = 0; K5 f; function<void(int,int)> rec = [&](int i, int j) { if (j == 5) { n++; need(at[code(f)] >= 0, "coverage"); return; } if (i == j) { rec(0, j+1); return; } for (int c = 0; c < 6; c++) { bool ok = true; for (int k = 0; k < i && ok; k++) ok = allowed[f[e(k,i)]][f[e(k,j)]][c]; if (ok) { f[e(i,j)] = c; rec(i+1, j); } } }; rec(0, 1); need(n == (long)entries.size(), "coverage count"); }

    vector<K6> reps; unordered_map<Code,int> where; where.reserve(1 << 24); long extensions = 0, zero = 0;
    vector<array<int,15>> p6; { array<int,6> q{0,1,2,3,4,5}; do { array<int,15> m; for (int b = 1; b < 6; b++) for (int a = 0; a < b; a++) m[e(a,b)] = e(q[a],q[b]); p6.push_back(m); } while (next_permutation(q.begin(), q.end())); }
    for (size_t r = 0; r < roots.size(); r++) {
        K6 g; for (int j = 0; j < 10; j++) g[j] = roots[r][j];
        function<void(int)> rec = [&](int i) {
            if (i == 5) {
                extensions++; Int s = 0;
                for (int v = 0; v < 6; v++) { int o[5], k = 0; for (int u = 0; u < 6; u++) if (u != v) o[k++] = u; K5 f; for (int b = 1; b < 5; b++) for (int a = 0; a < b; a++) f[e(a,b)] = g[e(o[a],o[b])]; const Entry& n = entries[at[code(f)]]; for (int a = 0; a < 5; a++) s += weight[n.root][n.point[a]][n.hue[g[e(o[a],v)]]]; }
                need(s >= 0, "nonnegative score"); if (s != 0) return; zero++;
                if (where.count(code(g))) return;
                int id = reps.size(); reps.push_back(g);
                for (auto& m : p6) for (auto& c : hues) { K6 t; for (int j = 0; j < 15; j++) t[j] = c[g[m[j]]]; where.emplace(code(t), id); }
                return;
            }
            for (int c = 0; c < 6; c++) { bool ok = true; for (int k = 0; k < i && ok; k++) ok = allowed[g[e(k,i)]][g[e(k,5)]][c]; if (ok) { g[e(i,5)] = c; rec(i+1); } }
        };
        rec(0);
    }
    printf("extensions %ld zero-score extensions %ld zero-score labeled colorings %zu orbits %zu\n", extensions, zero, where.size(), reps.size()); fflush(stdout);

    vector<char> alive(reps.size(), 1);
    for (int round = 1; ; round++) {
        int removed = 0;
        for (size_t r = 0; r < reps.size(); r++) if (alive[r]) {
            int g[7][7] = {}; for (int b = 1; b < 6; b++) for (int a = 0; a < b; a++) g[a][b] = g[b][a] = reps[r][e(a,b)];
            int got[6] = {};
            function<void(int)> rec = [&](int i) {
                if (i == 6) {
                    bool fresh = false; for (int k = 0; k < 6; k++) fresh |= !(got[k] >> g[k][6] & 1); if (!fresh) return;
                    for (int v = 0; v < 6; v++) { int o[6], k = 0; for (int u = 0; u < 7; u++) if (u != v) o[k++] = u; K6 f; for (int b = 1; b < 6; b++) for (int a = 0; a < b; a++) f[e(a,b)] = g[o[a]][o[b]]; auto it = where.find(code(f)); if (it == where.end() || !alive[it->second]) return; }
                    for (int k = 0; k < 6; k++) got[k] |= 1 << g[k][6]; return;
                }
                for (int c = 0; c < 6; c++) { bool ok = true; for (int k = 0; k < i && ok; k++) ok = allowed[g[k][i]][g[k][6]][c]; if (ok) { g[i][6] = c; rec(i+1); } }
            };
            // g[6][..] is never read since point 6 always comes last
            rec(0); for (int k = 0; k < 6; k++) if (got[k] != 63) { alive[r] = 0; removed++; break; }
        }
        printf("round %d removed %d\n", round, removed); fflush(stdout); if (!removed) break;
    }
    // compare with patterns.txt as sets of orbits
    set<int> mine, theirs; for (size_t r = 0; r < reps.size(); r++) if (alive[r]) mine.insert(r);
    ifstream in(argc > 1 ? argv[1] : "patterns.txt"); long lines = 0;
    while (in >> word) { K6 f; need(word.size() == 15, "pattern word"); for (int j = 0; j < 15; j++) f[j] = word[j]-'0'; auto it = where.find(code(f)); need(it != where.end() && theirs.insert(it->second).second, "patterns.txt entry"); lines++; }
    need(mine == theirs, "patterns.txt"); printf("surviving orbits %zu, equal to patterns.txt (%ld lines)\nALL PATTERN CHECKS PASSED\n", mine.size(), lines);
}
