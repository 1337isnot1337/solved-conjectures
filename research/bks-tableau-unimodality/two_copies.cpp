// Hook counts in gap sets (LARGE-TILT.md, "Small gap sets").
// Usage: two_copies P n0 defect
// Lists every shape with n >= n0, at least P cells off a longest line and a valid point, for which some
// gap set G with maximum at most P has fewer than 2|G|-defect hooks.  Shapes are built from the bottom:
// a partition beta of size < P, then a rows of lengths w+alpha_i with |alpha| < P and a <= w <= 2P-1.
// For w = 2P-1 the counts are those of every larger w (the last P places of a row do not meet beta).
#include <omp.h>

#include <cstdio>
#include <algorithm>
#include <cstdlib>
#include <functional>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
typedef unsigned Mask;                   // bit j-1 stands for the integer j
typedef vector<pair<Mask, int>> Demand;  // gap set and number of hooks still required

static int P, N0, DEFECT, W;

static vector<pair<Mask, int>> gap_sets() {
  vector<pair<Mask, int>> out;
  // S holds the nongaps up to i-1.  An integer that is a sum of two nongaps is a nongap.
  function<void(int, unsigned long long)> rec = [&](int i, unsigned long long S) {
    if (i > P) return;
    bool forced = false;
    for (int a = 1; a <= i / 2; a++)
      if ((S >> a & 1) && (S >> (i - a) & 1)) forced = true;
    if (!forced) {  // i is the largest gap: everything above is a nongap
      Mask G = 0;
      for (int j = 1; j <= i; j++)
        if (!(S >> j & 1)) G |= 1u << (j - 1);
      out.push_back({G, __builtin_popcount(G)});
      rec(i + 1, S);
    }
    rec(i + 1, S | (1ull << i));
  };
  rec(1, 0);
  return out;
}

// hooks at most P in a new top row of length L over columns of the given heights
static Mask row_hooks(const vector<int>& height, int L) {
  Mask m = 0;
  for (int j = 0; j < L && j < P; j++) {
    int c = L - 1 - j, h = j + 1 + (c < (int)height.size() ? height[c] : 0);
    if (h <= P) m |= 1u << (h - 1);
  }
  return m;
}

static void reduce(const Demand& in, Mask row, Demand& out) {
  out.clear();
  for (auto& x : in) {
    int left = x.second - __builtin_popcount(x.first & row);
    if (left > 0) out.push_back({x.first, left});
  }
}

// number of cells outside the two longest rows, or outside the two longest columns if that is smaller
static int outside_two_lines(const vector<int>& rows) {  // rows from bottom to top
  int n = 0, wide = 0, l = rows.size();
  for (int x : rows) n += x, wide += x >= 2;
  int two_rows = rows.back() + (l > 1 ? rows[l - 2] : 0);
  return n - max(two_rows, l + wide);
}

struct Result {
  long nodes = 0;
  map<int, long> count;      // by number of cells outside two lines
  map<int, string> example;  // one shape for each
};

static void add_rows(Result& R, vector<int>& rows, const Demand& need, const vector<int>& height, int n,
                     int w, int a, int alpha, int alpha_sum) {
  if (a >= w) return;
  for (int x = alpha; alpha_sum + x < P; x++) {
    int L = w + x;
    Demand rest;
    reduce(need, row_hooks(height, L), rest);
    R.nodes++;
    rows.push_back(L);
    if (!rest.empty()) {
      int n2 = n + L, m = n2 - max(L, (int)rows.size());
      bool rectangle = true;
      for (int y : rows) rectangle &= y == rows[0];
      if (n2 >= N0 && m >= P && a + 1 >= 2 && !rectangle) {
        int r = outside_two_lines(rows);
        if (!R.count[r]++) {
          string s = "n=" + to_string(n2) + " shape";
          for (int i = rows.size() - 1; i >= 0; i--) s += " " + to_string(rows[i]);
          s += " G";
          for (int j = 0; j < P; j++)
            if (rest[0].first >> j & 1) s += " " + to_string(j + 1);
          R.example[r] = s;
        }
      }
      vector<int> h2(max((int)height.size(), L), 0);
      for (size_t i = 0; i < height.size(); i++) h2[i] = height[i];
      for (int i = 0; i < L; i++) h2[i]++;
      add_rows(R, rows, rest, h2, n2, w, a + 1, x, alpha_sum + x);
    }
    rows.pop_back();
  }
}

int main(int argc, char** argv) {
  if (argc != 4) return 2;
  P = atoi(argv[1]), N0 = atoi(argv[2]), DEFECT = atoi(argv[3]), W = 2 * P - 1;
  auto gaps = gap_sets();
  Demand start;
  for (auto& g : gaps)
    if (2 * g.second - DEFECT > 0) start.push_back({g.first, 2 * g.second - DEFECT});
  vector<vector<int>> betas;  // rows from bottom to top
  vector<int> r;
  function<void(int, int)> rec = [&](int room, int least) {
    betas.push_back(r);
    for (int x = least; x <= room; x++) r.push_back(x), rec(room - x, x), r.pop_back();
  };
  rec(P - 1, 1);
  vector<Result> part(omp_get_max_threads());
#pragma omp parallel for schedule(dynamic, 1)
  for (size_t b = 0; b < betas.size(); b++) {
    Result& R = part[omp_get_thread_num()];
    vector<int> rows, height;
    Demand need = start, next;
    int n = 0;
    for (int L : betas[b]) {
      reduce(need, row_hooks(height, L), next);
      need.swap(next);
      n += L;
      if ((int)height.size() < L) height.resize(L, 0);
      for (int i = 0; i < L; i++) height[i]++;
    }
    if (need.empty()) continue;
    rows = betas[b];
    for (int w = max(2, rows.empty() ? 2 : rows.back()); w <= W; w++)
      add_rows(R, rows, need, height, n, w, 0, 0, 0);
  }
  Result T;
  for (auto& R : part) {
    T.nodes += R.nodes;
    for (auto& z : R.count) T.count[z.first] += z.second;
    for (auto& z : R.example) T.example.insert(z);
  }
  printf("P=%d n>=%d defect=%d: %zu gap sets, %zu lower parts, %ld rows added\n", P, N0, DEFECT, gaps.size(),
         betas.size(), T.nodes);
  if (T.count.empty()) puts("  no nonrectangular shape below the bound");
  for (auto& z : T.count)
    printf("  %ld shapes with %d cells outside two lines, e.g. %s\n", z.second, z.first,
           T.example[z.first].c_str());
}
