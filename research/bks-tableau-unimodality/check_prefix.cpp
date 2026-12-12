// BKS 8.3(1), bounded prefixes in the large tilt range.
// g++ -std=c++17 -O3 check_prefix.cpp -lgmpxx -lgmp -o check_prefix
#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int high = 830;

int cutoff(int d) { return d <= 12 ? (10560 + d - 2) / (d - 1) : high; }

int main() {
  std::int64_t comparisons = 0;
  int rectangles = 0;
  std::vector<mpz_class> start(cutoff(2) + 1);
  start[0] = 1;
  for (int d = 2; d < high; ++d) {
    const int K = cutoff(d);
    if (static_cast<int>(start.size()) < K + 1)
      throw std::runtime_error("missing diagonal");
    // By transpose this is the rectangle of height d and width d-1.
    std::vector<mpz_class> p(start.begin(), start.begin() + (K + 1));
    for (int L = d; L < K; ++L) {
      for (int i = 1; i <= d; ++i) {
        const int num = d * (L - 1) + i;
        const int hook = L - 1 + i;
        if (hook > K)
          break;
        for (int j = K; j >= num; --j)
          p[j] -= p[j - num];
        for (int j = hook; j <= K; ++j)
          p[j] += p[j - hook];
      }
      if (L == d + 1)
        start = p;
      if (d * L >= 1024) {
        if (p[0] != 1 || p[1] != 0 || p[2] != 1)
          throw std::runtime_error("wrong initial coefficients");
        for (int k = L + 1; k <= K; ++k) {
          if (p[k] < p[k - 1]) {
            std::cerr << "drop at " << d << " x " << L << " degree " << k
                      << '\n';
            return 1;
          }
          ++comparisons;
        }
        ++rectangles;
      }
    }
    if (d <= 12 || d % 25 == 0)
      std::cout << "through height " << d << ": " << rectangles
                << " rectangles, " << comparisons << " comparisons"
                << std::endl;
  }
  std::cout << "PASS " << rectangles << " rectangles and " << comparisons
            << " comparisons" << std::endl;
}
