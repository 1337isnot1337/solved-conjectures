// Certify the finite range of Dukes 4.1(ii) using only integer arithmetic.
// A Term is v * 2^(e-63), rounded down. Zero sorts below every positive term.
// See FINITE.md for propagation of the error and the window decomposition.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

namespace {
using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U top = U(1) << 63;
constexpr int last = 4095;
static_assert(std::numeric_limits<int>::digits >= 31);

struct Term {
  U v = 0;
  int e = -1000000;
};

Term add(Term a, Term b) {
  if (a.e < b.e)
    std::swap(a, b);
  int shift = a.e - b.e;
  if (shift >= 64)
    return a;
  U total = a.v + (b.v >> shift);
  if (total < a.v)
    return {top | (total >> 1), a.e + 1};
  return {total, a.e};
}

bool margin(Term left, Term middle, Term right) {
  if (!middle.v)
    return false;
  if (!left.v || !right.v)
    return true;
  int d = 2 * middle.e - left.e - right.e;
  if (d >= 3)
    return true;
  if (d <= -2)
    return false;
  // Compare high halves after taking out a common power of 2.
  U x = U((Wide(middle.v) * middle.v) >> 64);
  U y = U((Wide(left.v) * right.v) >> 64);
  if (d < 0)
    x >>= -d;
  else
    y >>= d;
  return x > y && x - y >= (y >> 36) + 3;
}

using Row = std::vector<Term>;
int degree(int n) { return n * (n - 1) / 2; }
void next(int n, const Row &older, const Row &old, Row &out) {
  int width = n - 1;
  std::vector<Term> suffix(width + 1);
  for (int r = 0; r < 2; ++r) {
    std::fill(suffix.begin(), suffix.end(), Term{});
    for (int base = r; base <= degree(n); base += 2 * width) {
      int count = std::min(width, (degree(n) - base) / 2 + 1);
      auto entry = [&](int j) {
        int k = base + 2 * j - 1;
        return k < 0 || k > degree(n - 2) ? Term{} : older[k];
      };
      Term prefix;
      for (int j = 0; j < count; ++j) {
        prefix = add(prefix, entry(j));
        int k = base + 2 * j;
        Term single = k > degree(n - 1) ? Term{} : old[k];
        out[k] = add(single, add(prefix, suffix[j + 1]));
      }
      if (count == width) {
        for (int j = width - 1; j >= 1; --j)
          suffix[j] = add(entry(j), suffix[j + 1]);
      }
    }
  }
}
U exact(Term t) { return t.v ? t.v >> (63 - t.e) : 0; }
bool test(int n, int i, const Row &a, int &ties) {
  Term l = a[i - 2], m = a[i], r = a[i + 2];
  if (n >= 7)
    return margin(l, m, r);
  U x = exact(m) * exact(m), y = exact(l) * exact(r);
  if (x == y) {
    std::cout << "tie " << n << ' ' << i << '\n';
    ++ties;
  }
  return x >= y;
}
} // namespace

int main() {
  Row a(degree(last) + 1), b(degree(last) + 1), c(degree(last) + 1);
  a[0] = b[0] = Term{top, 0};
  U tested = 0;
  int ties = 0;
  for (int n = 2; n <= last; ++n) {
    next(n, a, b, c);
    for (int i = 2; i <= degree(n) - 2; ++i) {
      if (!test(n, i, c, ties)) {
        std::cerr << "uncertified " << n << ' ' << i << '\n';
        return 1;
      }
      ++tested;
    }
    a.swap(b);
    b.swap(c);
    if (n % 512 == 0 || n == last)
      std::cout << "through " << n << " determinants " << tested << std::endl;
  }
  if (ties != 4 || tested != 11444846600ULL)
    return 2;
  std::cout << "certified\n";
}
