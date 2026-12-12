// Bounded computation for the off-diagonal marked kernel. Compile with
// signed-overflow checks enabled. Input tables and types come from verify.py.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U = uint64_t;
using I = long long;
using V = vector<I>;
int lengths[10], cid[40], nb;
int len[40], mate[40];
int ctz(U x) { return __builtin_ctzll(x); }
int layer[3] = {2, 8, 32};
int maskid[2048];
vector<V> tables[3];
void load() {
  for (int k = 0; k < 3; k++) {
    V x(layer[k] * layer[k] * (40 - 3 * k));
    for (I &v : x) {
      cin >> v;
      assert(cin && -4100000000LL < v && v < 4100000000LL);
    }
    tables[k].push_back(move(x));
  }
}
void init(vector<int> p) {
  nb = p.size();
  assert(nb >= 1 && nb <= 10 && is_sorted(p.begin() + 1, p.end()));
  int s = 0;
  for (int j = 0; j < nb; j++) {
    assert(p[j] >= 2 && p[j] <= 20 && s + p[j] * 2 <= 40);
    int a = lengths[j] = p[j] * 2;
    for (int i = 0; i < a; i++) {
      cid[s + i] = j;
      len[s + i] = a;
      mate[s + i] = s + (i + (i % 2 ? 1 : a - 1)) % a;
    }
    s += a;
  }
  assert(s == 40);
  // Pre-sum choices of singular mode on untouched cycles.
  fill(maskid, maskid + 2048, -1);
  map<vector<int>, int> ids;
  for (int k = 0; k < 3; k++)
    tables[k].resize(1);
  for (int mask = 0; mask < (1 << nb); mask += 2) {
    vector<int> key;
    for (int j = 0; j < nb; j++)
      if (mask >> j & 1)
        key.push_back(lengths[j]);
    auto [it, fresh] = ids.emplace(key, ids.size());
    maskid[mask] = it->second;
    if (fresh && mask) {
      int prev = maskid[mask & (mask - 1)];
      for (int k = 0; k < 3; k++) {
        auto &q = tables[k][prev];
        int d = layer[k] * layer[k] * lengths[ctz(mask)];
        V b(int(q.size()) > d ? q.size() - d : 0);
        for (int i = 0; i < int(b.size()); i++)
          b[i] = q[i] + q[i + d];
        tables[k].push_back(move(b));
      }
    }
  }
}
using Perm = array<unsigned char, 40>;
// Keep the root cycle fixed. On other cycles use colour-preserving
// rotations and reflections, then sort equal-length blocks.
U canon(U x, Perm &p) {
  U rep = x & ((U(1) << lengths[0]) - 1);
  array<pair<U, int>, 10> tmp;
  for (int j = 0; j < lengths[0]; j++)
    p[j] = j;
  int m = 0, s = lengths[0];
  for (int i = 1; i < nb; i++) {
    int l = lengths[i];
    U q = (x >> s) & ((U(1) << l) - 1);
    U y = q;
    int move = 0;
    if (q)
      for (int j = 1; j < l; j++) {
        U z = 0;
        for (U v = q; v; v &= v - 1) {
          int r = ctz(v);
          int u = j % 2 ? j + l - r : j + r;
          z |= U(1) << (u % l);
        }
        if (z < y)
          y = z, move = j;
      }
    for (int r = 0; r < l; r++)
      p[s + r] = (move % 2 ? move + l - r : move + r) % l;
    tmp[m++] = {y, s};
    s += l;
    if (i + 1 == nb || lengths[i + 1] != l) {
      sort(tmp.begin(), tmp.begin() + m);
      for (int k = 0; k < m; k++) {
        int offset = s - (m - k) * l;
        rep |= tmp[k].first << offset;
        int t = tmp[k].second;
        for (int j = t; j < t + l; j++)
          p[j] += offset;
      }
      m = 0;
    }
  }
  return rep;
}
// Each pinned vertex starts one path through unpinned vertices. Its
// index shift records the path length and the two marked endpoints.
template <int s> inline I kernel(U x, U y = 0) {
  constexpr int b = 2 * (1 << (2 * s));
  int paths[8], k = 0;
  int mask = (1 << nb) - 1;
  U a = x | y | 1;
  while (a) {
    int i = ctz(a), j = i;
    int m = cid[i];
    mask ^= 1 << m;
    do {
      a &= a - 1;
      int r = a ? ctz(a) : 40;
      int v = (r < 40 && cid[r] == m) ? r : i;
      int t = v - j - 1 + (v == i ? len[i] : 0);
      int u1 = !j ? 1 : (x >> j & 1) ? 2 : 8;
      int u2 = !v ? 1 : (x >> v & 1) ? 2 : 8;
      paths[k++] = b * b * t + (j % 2 ? u1 : b * u1) + (v % 2 ? b * u2 : u2);
      j = v;
    } while (j != i);
  }
  assert(k == 1 + 3 * s && maskid[mask] >= 0);
  const auto &table = tables[s][maskid[mask]];
  assert(accumulate(paths, paths + k, 0) < int(table.size()));
  const I *Q = table.data();
  // Complementary mode assignments have equal value. Fix the last mode.
  if (s == 0)
    return 2 * Q[0];
  auto eight = [&](int v) {
    int i = paths[0], j = paths[1], k = paths[2];
    auto four = [&](int r) {
      return Q[r] + Q[r + i] + Q[r + j] + Q[r + i + j];
    };
    return four(v) + four(v + k);
  };
  if (s == 1)
    return 2 * eight(0);
  int i = paths[3], j = paths[4], l = paths[5];
  return 2 * (eight(0) + eight(i) + eight(j) + eight(i + j) + eight(l) +
              eight(l + i) + eight(l + j) + eight(l + i + j));
}
constexpr int R = 39, J = R * (R - 1) / 2, M = R * (R - 1) * (R - 2) / 6;
struct Row {
  int a, b, c;
};
Row faces[M];
U keys[M];
int edge(int a, int b) {
  return a > b ? (a - 1) * (a - 2) / 2 + b - 1 : (b - 1) * (b - 2) / 2 + a - 1;
}
int adj[J][R - 2], eid[J][2];
int rep[M];
Perm perms[M];
void link() {
  int u = 0, ps[J] = {};
  for (int i = 2; i <= R; i++)
    for (int j = 1; j < i; j++) {
      int z = edge(i, j);
      eid[z][0] = i;
      eid[z][1] = j;
      for (int k = 1; k < j; k++) {
        int a = edge(i, k), b = edge(j, k);
        faces[u] = {z, a, b};
        keys[u] = (U(1) << i) | (U(1) << j) | (U(1) << k);
        adj[z][ps[z]++] = u;
        adj[a][ps[a]++] = u;
        adj[b][ps[b]++] = u;
        u++;
      }
    }
  assert(u == M);
}
using PV = array<I, J>;
using FV = array<I, M>;
inline I sumface(const PV &P, int i) {
  auto [a, b, c] = faces[i];
  return P[a] + P[b] + P[c];
}
// An integer approximation to projection onto pair functions. Only the
// subsequent upper-bound inequalities matter, not least-squares optimality.
I project(const FV &F, PV &p) {
  I z[R + 1] = {}, s = 0;
  for (int j = 0; j < J; j++) {
    I g = 0;
    for (int i : adj[j])
      g += F[i];
    p[j] = g;
    z[eid[j][0]] += g;
    z[eid[j][1]] += g;
    s += g;
  }
  I u = 2 * (s / 3) / (R - 2);
  for (int i = 1; i <= R; i++)
    z[i] = (z[i] - u) / (2 * R - 6);
  I A = 0;
  for (int j = 0; j < J; j++) {
    p[j] = (p[j] - z[eid[j][0]] - z[eid[j][1]]) / (R - 4);
    A += p[j];
  }
  return A;
}
// Start at the maximum incident value, then lower each pair price while
// keeping the sum of the three prices on each triple at least 3 Z.
I checkprice(FV &Z) {
  PV P;
  I total = 0;
  for (int j = 0; j < J; j++) {
    I r = INT64_MIN;
    for (int i : adj[j])
      r = max(r, Z[i]);
    P[j] = r;
    total += r;
  }
  for (int i = 0; i < M; i++)
    Z[i] = 3 * Z[i] - sumface(P, i);
  for (int j = 0; j < J; j++) {
    I r = INT64_MIN;
    for (int i : adj[j])
      r = max(r, Z[i]);
    assert(r <= 0);
    total += r;
    for (int i : adj[j])
      Z[i] -= r;
  }
  return total;
}
void solve() {
  map<U, int> ids;
  vector<int> multiplicity;
  for (int j = 0; j < M; j++) {
    U k = canon(keys[j], perms[j]);
    auto [it, fresh] = ids.emplace(k, ids.size());
    if (fresh)
      multiplicity.push_back(0);
    rep[j] = it->second;
    ++multiplicity[rep[j]];
    U v = 0;
    for (U t = keys[j]; t; t &= t - 1)
      v |= U(1) << perms[j][ctz(t)];
    assert(v == k && perms[j][0] == 0);
    U vertices = 0;
    for (int x = 0; x < 40; ++x) {
      int y = perms[j][x];
      assert(y < 40 && perms[j][x ^ 1] == (y ^ 1) &&
             perms[j][mate[x]] == mate[y]);
      vertices |= U(1) << y;
    }
    assert(vertices == (U(1) << 40) - 1);
  }
  int y = ids.size();
  vector<U> k(y);
  vector<Row> a(y);
  vector<I> b(y);
  I z = kernel<0>(0);
  cout << ' ' << z << '\n' << y << '\n';
  for (auto [x, h] : ids) {
    k[h] = x;
    U t = x;
    int j = ctz(t);
    t &= t - 1;
    int l = ctz(t);
    t &= t - 1;
    a[h] = {j, l, ctz(t)};
    b[h] = kernel<1>(x);
  }
  vector<PV> p(y);
  vector<FV> f(y);
  vector<I> tot(y);
  for (int h = 0; h < y; h++) {
    U x = k[h];
    auto &F = f[h];
    F.fill(0);
    for (int i = 0; i < M; i++) {
      if (!(x & keys[i]))
        F[i] = kernel<2>(x, keys[i]) - b[h] - b[rep[i]] + z;
    }
    tot[h] = project(F, p[h]);
  }
  // G[D] projects the transposed row onto T. Its projection onto D
  // supplies the correction for projecting both variables.
  for (int h = 0; h < y; h++) {
    auto &Z = f[h];
    FV G;
    PV q;
    auto [j, l, s] = a[h];
    for (int i = 0; i < M; i++) {
      auto &r = p[rep[i]];
      auto &v = perms[i];
      int u = v[j], w = v[l], d = v[s];
      G[i] = r[edge(u, w)] + r[edge(u, d)] + r[edge(w, d)];
    }
    I m = project(G, q);
    // Separately lower bound the full disjoint row against the design.
    FV H;
    for (int i = 0; i < M; i++)
      H[i] = ((k[h] & keys[i]) ? 0 : b[h] + b[rep[i]] - z) + Z[i];
    // Averaging over a second exterior triple recovers the first
    // moment before rounding. Check the two directed rounding bounds.
    I diff = accumulate(H.begin(), H.end(), I(0)) - 7140 * b[h];
    assert(0 <= diff && diff <= 7140 * ((1 << 16) + (1 << 13)));
    for (auto &x : H)
      x = -x;
    PV q0;
    I w = project(H, q0);
    for (int i = 0; i < M; i++)
      H[i] -= sumface(q0, i);
    I lower = -3 * w - checkprice(H);
    for (int i = 0; i < M; i++)
      Z[i] += sumface(q, i) - G[i] - sumface(p[h], i);
    I rem = checkprice(Z);
    I upper = 3 * (2 * tot[h] - m) + rem;
    cout << k[h] << ' ' << b[h] << ' ' << upper << ' ' << multiplicity[h] << ' '
         << lower << '\n';
  }
}
int main() {
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  load();
  link();
  int r;
  while (cin >> r) {
    assert(r >= 1 && r <= 10);
    vector<int> P(r);
    for (int &v : P)
      if (!(cin >> v))
        return 2;
    init(P);
    cout << r;
    for (int z : P)
      cout << ' ' << z;
    solve();
    cout.flush();
  }
}
