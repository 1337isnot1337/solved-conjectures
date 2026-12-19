// Check BKS 8.3(1) exactly for rectangles of area 31 through 1023.
// g++ -std=c++17 -O3 check_rectangles.cpp -lgmpxx -lgmp -o check_rectangles
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

#include <gmpxx.h>

static void require(bool claim) {
  if (!claim)
    throw std::runtime_error("failed exact check");
}

int main() {
  constexpr int bound = 1023;
  int rectangles = 0;
  std::int64_t comparisons = 0;
  for (int d = 2; d * d <= bound; ++d) {
    std::vector<mpz_class> p(1, 1);
    mpz_class mass = 1;
    int oldDegree = 0, checked = 0;
    for (int L = 2; L * d <= bound; ++L) {
      const int n = d * L;
      const int degree = n * (d - 1) * (L - 1) / 2;
      const int stop = degree / 2;
      // The previous polynomial is stored through floor(oldDegree/2).
      p.resize(stop + 1);
      for (int k = oldDegree / 2 + 1; k <= std::min(stop, oldDegree); ++k)
        p[k] = p[oldDegree - k];

      // Append a column to the rectangle. Multiply by the new
      // factorial factors and divide by the new hook factors.
      mpz_class den = 1;
      for (int i = 1; i <= d; ++i) {
        int num = n - d + i, hook = L - 1 + i;
        for (int j = stop; j >= num; --j)
          p[j] -= p[j - num];
        for (int j = hook; j <= stop; ++j)
          p[j] += p[j - hook];
        mass *= num;
        den *= hook;
      }
      require(mass % den == 0);
      mass /= den;
      mpz_class total = 0;
      for (auto &x : p)
        total += x;
      total *= 2;
      if (degree % 2 == 0)
        total -= p.back();
      require(total == mass);
      if (n > 30 && L >= d) {
        require(p[0] == 1 && p[1] == 0 && p[2] == 1);
        for (int k = 2; k <= stop; ++k) {
          if (p[k] < p[k - 1]) {
            std::cerr << "drop at " << d << " x " << L << " degree " << k
                      << '\n';
            return 1;
          }
          ++comparisons;
        }
        ++checked;
      }
      oldDegree = degree;
    }
    rectangles += checked;
    std::cout << "height " << d << ": " << checked << " rectangles, cumulative "
              << comparisons << " comparisons" << std::endl;
  }
  std::cout << "PASS " << rectangles << " rectangles and " << comparisons
            << " comparisons" << std::endl;
}
