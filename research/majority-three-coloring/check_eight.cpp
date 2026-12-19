// Verification for PAIRED.md, on eight vertices. Use GNU C++17 and OpenMP.
#ifdef NDEBUG
#error "This check requires assertions"
#endif
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

using Count = uint64_t;
using Rows = array<int, 8>;
using Cover = array<int, 8>;
using Family = bitset<256>; // one bit per subset
int size_of(int mask) { return __builtin_popcount((unsigned)mask); }
int first(int mask) {
  assert(mask);
  return __builtin_ctz((unsigned)mask);
}
constexpr int fact[] = {1, 1, 2, 6, 24, 120, 720, 5040, 40320};
int choose(int n, int k) { return fact[n] / fact[k] / fact[n - k]; }

// Independent count. Pick each degree-one successor or the flag -1.
// Each remaining row can then be chosen independently of the others.
Count labelled(int i, Rows &next) {
  if (i < 8) {
    Count sum = 0;
    for (int x = -1; x < 8; x++)
      if (x != i) {
        next[i] = x;
        sum += labelled(i + 1, next);
      }
    return sum;
  }
  Rows heads{};
  for (int x = 0; x < 8; x++) {
    int y = next[x];
    if (y < 0 || next[y] < 0)
      continue;
    int z = next[y];
    if (next[z] == x)
      return 0;
    if (next[z] < 0)
      ++heads[z];
  }
  Count ways = 1;
  for (int v = 0; v < 8; v++)
    if (next[v] < 0) {
      int h = heads[v];
      ways *= 58 + h * (h - 1) / 2;
    }
  return ways;
}

vector<int> choices[8][6];            // vertex, outdegree tag
Family safe[8][256], universal[8][6]; // for one row, for all rows of one tag
int mult[8][256][256];                // vertex, cuts, outgoing mask
vector<array<int, 2>> splits[256];
vector<array<int, 3>> parts[256];
vector<int> by_size;

void prepare() {
  for (int m = 0; m < 256; m++) {
    by_size.push_back(m);
    // Unordered binary and ternary partitions. Permit empty parts.
    for (int a = m;; a = (a - 1) & m) {
      int rest = m ^ a;
      if (a >= rest)
        splits[m].push_back({a, rest});
      for (int b = rest;; b = (b - 1) & rest) {
        int c = rest ^ b;
        if (a >= b && b >= c)
          parts[m].push_back({a, b, c});
        if (!b)
          break;
      }
      if (!a)
        break;
    }
    auto spread = [](const auto &p) {
      int low = 8, high = 0;
      for (int x : p) {
        low = min(low, size_of(x));
        high = max(high, size_of(x));
      }
      return high - low;
    };
    auto balanced = [&](const auto &a, const auto &b) { return spread(a) < spread(b); };
    sort(splits[m].begin(), splits[m].end(), balanced);
    sort(parts[m].begin(), parts[m].end(), balanced);
  }
  sort(by_size.begin(), by_size.end(),
       [](int a, int b) { return size_of(a) > size_of(b); });

  for (int v = 0; v < 8; v++) {
    for (int r = 0; r < 256; r++)
      if (!(r >> v & 1)) {
        int d = size_of(r);
        if (d == 4 || d == 6)
          continue;
        choices[v][min(d, 5)].push_back(r);
        for (int s = 0; s < 256; s++)
          if (!(s >> v & 1) || 2 * size_of(s & r) <= d)
            safe[v][r].set(s);
      }
    for (int t : {0, 1, 2, 3, 5}) {
      universal[v][t].set();
      for (int r : choices[v][t])
        universal[v][t] &= safe[v][r];
    }
    // Bit j marks a cut after j. Multiply the binomial coefficients
    // of the groups strictly after v for each possible new row.
    for (int cuts = 0; cuts < 256; cuts++)
      for (int row = 0; row < 256; row++) {
        int w = 1;
        for (int j = v + 1; j < 8;) {
          int start = j, hits = 0;
          do {
            hits += row >> j & 1;
            ++j;
          } while (j < 8 && !(cuts >> (j - 1) & 1));
          w *= choose(j - start, hits);
        }
        mult[v][cuts][row] = w;
      }
  }
}

// Find the repeated safe set A and the three disjoint pairs.
// For a partial graph the trial limit just decides when to branch further.
bool find_cover(const Family &f, int limit, Cover &out) {
  int memo[256];
  fill_n(memo, 256, -2);
  for (int a : by_size)
    if (f[a])
      for (const auto &p : parts[a]) {
        if (limit == 0)
          return false;
        if (limit > 0)
          --limit;
        bool ok = true;
        for (int j = 0; j < 3; j++) {
          int u = (255 ^ a) | p[j];
          int &x = memo[u];
          if (x == -2) {
            x = -1;
            for (auto [b, c] : splits[u])
              if (f[b] && f[c]) {
                x = b;
                break;
              }
          }
          if (x < 0) {
            ok = false;
            break;
          }
          out[2 * j] = x;
          out[2 * j + 1] = u ^ x;
        }
        if (ok) {
          out[6] = out[7] = a;
          return true;
        }
      }
  return false;
}

struct Prefix {
  Rows tag{}, row{};
  int i = 0, cuts = 0;
  Family f;
  Count weight = 1;

  bool permitted(int r) const {
    // Among interchangeable later vertices, put all wins first.
    int ties = 127 & ~((1 << (i + 1)) - 1) & ~cuts;
    if ((~r) & (r >> 1) & ties)
      return false;
    if (tag[i] == 1) {
      int x = first(r);
      if (x < i && tag[x] == 1) {
        int y = first(row[x]);
        if (y < i && tag[y] == 1 && row[y] == (1 << i))
          return false;
      }
    }
    if (tag[i] == 2) {
      for (int s = r; s; s &= s - 1) {
        int x = first(s);
        if (tag[x] != 1)
          return false;
        assert(x < i);
        int y = first(row[x]);
        if (tag[y] != 1 || row[y] != (1 << i))
          return false;
      }
    }
    return true;
  }

  Prefix extend(int r) const {
    Prefix p = *this;
    p.row[i] = r;
    p.f &= safe[i][r];
    p.cuts |= r ^ (r >> 1);
    p.weight *= mult[i][cuts][r];
    p.i++;
    return p;
  }

  void verify(const Cover &witness) const {
    // Recheck directly, even for a reused witness. For an unspecified
    // row the worst possible number of same-slot wins is at most |S|-1.
    Rows visits{};
    for (int s : witness)
      for (int mask = s; mask; mask &= mask - 1) {
        int v = first(mask);
        visits[v]++;
        if (v < i)
          assert(2 * size_of(s & row[v]) <= size_of(row[v]));
        else
          assert(2 * (size_of(s) - 1) <= tag[v]);
      }
    for (int d : visits)
      assert(d == 3);
    assert(witness[6] == witness[7]);
    for (int j = 0; j < 3; j++)
      assert(!(witness[2 * j] & witness[2 * j + 1]));
  }
};

// Divide the tree into small jobs before testing the covers.
vector<Prefix> jobs;
void schedule(const Prefix &p) {
  if (p.i == 4 || p.tag[p.i] == 5) {
    jobs.push_back(p);
    return;
  }
  for (int r : choices[p.i][p.tag[p.i]])
    if (p.permitted(r))
      schedule(p.extend(r));
}

struct Search {
  Family suffix[9];
  Count ways[9];
  Cover saved[9]{};
  bool known[9]{};
  int start = 0;

  explicit Search(const Rows &tag) {
    // Wait at least until all degree-one and degree-two tests are settled.
    // For speed, leave at most one degree-three row unspecified.
    while (start < 8 && tag[start] < 3)
      start++;
    while (start < 7 && tag[start + 1] == 3)
      start++;
    suffix[8].set();
    ways[8] = 1;
    for (int j = 7; j >= 0; j--) {
      suffix[j] = suffix[j + 1] & universal[j][tag[j]];
      ways[j] = ways[j + 1] * choices[j][tag[j]].size();
    }
  }
  Count run(const Prefix &p) {
    int i = p.i;
    if (i >= start) {
      const Family f = p.f & suffix[i];
      bool reuse = known[i];
      if (reuse)
        for (int s : saved[i])
          if (!f[s]) {
            reuse = false;
            break;
          }
      Cover fresh;
      if (reuse || find_cover(f, i == 8 ? -1 : i == start ? 12 : 45, fresh)) {
        if (!reuse) {
          saved[i] = fresh;
          known[i] = true;
        }
        p.verify(saved[i]);
        return p.weight * ways[i];
      }
    }
    if (i == 8) {
      cerr << "Unresolved rows";
      for (int r : p.row)
        cerr << " " << r;
      cerr << endl;
      abort();
    }
    Count answer = 0;
    for (int r : choices[i][p.tag[i]])
      if (p.permitted(r))
        answer += run(p.extend(r));
    return answer;
  }
};

int main() {
  Rows next{};
  const Count target = labelled(0, next);
  cout << "Independent count " << target << endl;
  prepare();
  for (int z = 0; z <= 8; z++)
    for (int a = 0; a <= 8 - z; a++)
      for (int b = 0; b <= 8 - z - a; b++)
        for (int c = 0; c <= 8 - z - a - b; c++) {
          Prefix p;
          int high = 8 - z - a - b - c;
          for (int j = 0; j < 8; j++)
            p.tag[j] = j < z           ? 0
                       : j < z + a     ? 1
                       : j < z + a + b ? 2
                       : j < 8 - high  ? 3
                                       : 5;
          for (int j = 0; j < 7; j++)
            if (p.tag[j] != p.tag[j + 1])
              p.cuts |= 1 << j;
          p.weight = fact[8] / fact[z] / fact[a] / fact[b] / fact[c] / fact[high];
          p.f.set();
          schedule(p);
        }
  cout << "Jobs " << jobs.size() << endl;
  Count covered = 0;
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : covered)
  for (int j = 0; j < (int)jobs.size(); j++) {
    Search search(jobs[j].tag);
    covered += search.run(jobs[j]);
  }
  cout << "Covered " << covered << endl;
  assert(covered == target && target == 318530781899145ULL);
}
