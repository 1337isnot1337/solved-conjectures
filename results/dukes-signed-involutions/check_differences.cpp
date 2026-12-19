// Optional cross-check. Push each coefficient to the two ends of every
// interval it generates, then reconstruct the parent by first differences.
// Compile using g++ -std=c++20 -O2 check_differences.cpp -lgmpxx -lgmp
#include <array>
#include <cassert>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <vector>

#ifdef NDEBUG
#error "Assertions required"
#endif

using Row = std::vector<mpz_class>;

void add_interval(Row &d, const Row &child, size_t offset, size_t width) {
  assert(offset + child.size() + 2 * width <= d.size());
  for (size_t j = 0; j < child.size(); ++j) {
    d[j + offset] += child[j];
    d[j + offset + 2 * width] -= child[j];
  }
}

template <int delta> void verify() {
  constexpr int sectors = delta + 1;
  using Table = std::array<Row, sectors>;
  Table older{}, prev{};
  for (int a = 0; a < sectors; ++a) {
    older[a].assign(1, mpz_class(a == 0 ? 1 : 0));
    prev[a].assign(2 - delta, mpz_class(1));
    assert(older[a][0] == (a == 0 ? 1 : 0) && prev[a][0] == 1);
  }
  std::uint64_t count = 0;
  for (int n = 2; n <= 511; ++n) {
    Table cur;
    const int N = n * (n - delta);
    for (int a = 0; a < sectors; ++a) {
      Row &d = cur[a];
      d.resize(N + 3);
      add_interval(d, prev[a], 0, 1);
      add_interval(d, prev[a ^ delta], 2 * n - 1 - delta, 1);
      // Keep the two transposition signs separate.
      add_interval(d, older[a], 1, n - 1);
      add_interval(d, older[a], 2 * n - 1 - 2 * delta, n - 1);
      if (n >= 4) {
        count += N + 1;
        for (int parity : {0, 1}) {
          int last_pos = -1, first_neg = N + 3;
          bool centered = true;
          for (int i = parity; i <= N + 2; i += 2) {
            if (d[i] > 0)
              last_pos = i;
            if (d[i] < 0 && first_neg == N + 3)
              first_neg = i;
            if ((2 * (i - 1) < N && d[i] < 0) || (2 * (i - 1) > N && d[i] > 0))
              centered = false;
          }
          const bool fail = delta == 0 && n == 6 && parity == 0;
          assert((first_neg < last_pos) == fail);
          if (!centered)
            std::cout << n << " " << a << " " << parity << "\n";
          if (n >= (delta ? 14 : 20))
            assert(centered);
        }
      }
      for (int i = 2; i <= N + 2; ++i) {
        d[i] += d[i - 2];
        assert(d[i] >= 0);
      }
      assert(d[N + 1] == 0 && d[N + 2] == 0);
      d.resize(N + 1);
      assert(d.front() == 1 && d.back() == 1);
    }
    older.swap(prev);
    prev.swap(cur);
    if (n % 100 == 0)
      std::cerr << "checked " << n << "\n";
  }
  std::cout << "delta " << delta << " total " << count << "\n";
}

int main() {
  verify<0>();
  verify<1>();
}
