// Project six-color assignments of the 89-vertex graph onto five-color
// assignments of its induced graph H. No external census is needed.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
using Mask = uint32_t;
constexpr int n = 22, k = 5, zcolor = k;
constexpr Mask full = (1u << n) - 1;
constexpr Mask I = (1u << 11) | (1u << 14) | (1u << 16);
constexpr array<Mask,n> adj = {
    642192,2142740,855050,180900,1179939,341016,486144,274697,
    2655440,1573962,131877,3149893,673954,1573090,3149897,1310987,
    3145829,2102360,2130148,13061,125456,477442
};
void require(bool ok) {
    if (!ok) throw runtime_error("Verification failed");
}
Mask neighbors(Mask set) {
    Mask result = 0;
    for (; set; set &= set - 1) result |= adj[countr_zero(set)];
    return result;
}
const Mask nearI = neighbors(I);
const Mask farI = full ^ nearI;

void verify_graph() {
    require(!(I & nearI));
    vector<Mask> left{0}, right{0};
    for (int v = 0; v < n; ++v) {
        require(!(adj[v] & (1u << v)) && !(adj[v] & ~full));
        for (int w = 0; w < n; ++w)
            require((adj[v] >> w & 1) == (adj[w] >> v & 1));
        left.push_back(adj[v] | (1u << n));
        right.push_back(adj[v] | (1u << n));
    }
    for (int v = 0; v < n; ++v)
        if (!(I >> v & 1)) left.push_back(adj[v]);
    right.push_back(I);
    int p = n + 1, q = p + int(left.size()), order = q + int(right.size());
    vector<vector<int>> e(order,vector<int>(order));
    auto link = [&](int i,int j) { e[i][j] = e[j][i] = 1; };
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            if (adj[i] >> j & 1) link(i,j);
    for (int i = p; i < order; ++i) {
        Mask label = i < q ? left[i-p] : right[i-q];
        for (int j = 0; j <= n; ++j)
            if (label >> j & 1) link(i,j);
    }
    for (int i = p; i < q; ++i)
        for (int j = q; j < order; ++j)
            if (!(left[i-p] & right[j-q])) link(i,j);
    int size = 0;
    for (int v = 0; v < order; ++v) {
        require(!e[v][v]);
        for (int w = 0; w < v; ++w) if (e[v][w]) {
            ++size;
            for (int x = 0; x < w; ++x) require(!e[v][x] || !e[w][x]);
        }
    }
    require(order == 89 && size == 749 && left.size() == 42 && right.size() == 24);
    cout << order << " vertices, " << size << " edges, correction "
         << size - int(left.size()*right.size()) << '\n';
}

using Sets = array<Mask,k+1>;
uint64_t count_g;
array<uint64_t,3> trials, calls;
Sets cls, missing;
Mask centers[k];
struct Request {
    int v;
    bool right;
    Mask options;
};
Request request[n+3];
int length, mode;
Mask allowC;

bool feasible(const Sets& choices, Mask except) {
    Mask good = I | (allowC & ~except);
    for (int j = 0; j < k; ++j) good |= choices[j];
    return good == full;
}

// blocked is N(U), plus vertices prohibited in U. Each added subset is
// monochromatic in the projected coloring, hence internally independent.
bool extend(int depth, Mask blocked, Mask NU, const Sets& choices) {
    ++calls[mode];
    if (depth == length) return true;
    auto [v,right,options] = request[depth];
    for (Mask o = options; o; o &= o - 1) {
        int t = countr_zero(o);
        Mask must = adj[v] & cls[t];
        if (must & blocked) continue;
        Mask more = neighbors(must);
        Sets next = choices;
        if (right) next[t] &= ~adj[v];
        if (feasible(next,NU | more) &&
            extend(depth + 1,blocked | more,NU | more,next)) return true;
    }
    return false;
}

void test(int a, int b, int d, int m) {
    mode = m;
    ++trials[m];
    Mask U = cls[d] & I;
    Mask NU = neighbors(U);
    Mask blocked = cls[a] | NU | (d == zcolor ? I : 0);
    Sets choices = missing;
    choices[b] = 0;
    choices[d] &= nearI;
    allowC = b == zcolor ? 0 : (d == zcolor ? nearI : full);
    Mask covered = 0;
    for (int i = 0; i < k; ++i) covered |= choices[i];
    if ((covered | I) != full) return;
    length = 0;
    for (Mask bits = I & ~covered; bits; bits &= bits - 1) {
        int v = countr_zero(bits);
        Mask options = 0;
        for (int c = 0; c < k; ++c)
            if (c != b && c != d && !(adj[v] & cls[c] & blocked))
                options |= 1u << c;
        if (!options) return;
        request[length++] = {v,false,options};
    }
    for (Mask bits = cls[a]; bits; bits &= bits - 1) {
        int v = countr_zero(bits);
        Mask options = 0;
        for (int c = 0; c < k; ++c) if (c != a) {
            Mask must = adj[v] & cls[c];
            if (must & blocked) continue;
            Sets next = choices;
            next[c] &= ~adj[v];
            if (feasible(next,NU | neighbors(must))) options |= 1u << c;
        }
        if (!options) return;
        request[length++] = {v,true,options};
    }
    sort(request,request+length,[](Request x,Request y) {
        return popcount(x.options) < popcount(y.options);
    });
    require(!extend(0,blocked,NU,choices));
}

void check_coloring() {
    ++count_g;
    Mask possible = 0;
    for (int i = 0; i < k; ++i) missing[i] = full ^ neighbors(cls[i]);
    for (int i = 0; i < k; ++i) {
        Mask forced = cls[i];
        for (int j = 0; j < k; ++j) if (i != j) forced &= ~missing[j];
        require(forced != 0);
        centers[i] = forced;
        if (!(forced & ~(I | nearI))) possible |= 1u << i;
    }
    for (; possible; possible &= possible-1) {
        int c = countr_zero(possible);
        for (int t = 0; t < k; ++t) if (t != c) {
            if (!(centers[c] & ~I)) {
                test(zcolor,c,t,0);
                test(t,c,zcolor,1);
            }
            if (!(centers[c] & ~nearI)) test(t,zcolor,c,2);
        }
    }
}

array<int,n> order;
void enumerate(int pos, int used) {
    if (pos == n) {
        require(used == k);
        check_coloring();
        return;
    }
    int v = order[pos];
    for (int t = 0; t < min(k,used+1); ++t) if (!(cls[t] & adj[v])) {
        cls[t] |= 1u << v;
        enumerate(pos+1,max(used,t+1));
        cls[t] ^= 1u << v;
    }
}

int main() {
    verify_graph();
    Mask done = 0;
    for (int i = 0; i < n; ++i) {
        int v = -1, best = -1;
        for (int w = 0; w < n; ++w) if (!(done >> w & 1)) {
            int score = n * popcount(done & adj[w]) + popcount(adj[w]);
            if (score > best) { v = w; best = score; }
        }
        order[i] = v;
        done |= 1u << v;
    }
    enumerate(0,0);
    require(count_g == 5515140);
    cout << count_g << " projected colorings\n";
    for (int i = 0; i < 3; ++i)
        cout << "case " << i << ": " << trials[i] << " tests, "
             << calls[i] << " extension nodes\n";
    cout << "No six-coloring.\n";
}
