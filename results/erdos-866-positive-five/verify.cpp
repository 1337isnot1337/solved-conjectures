// C++20, GCC or Clang with unsigned 128-bit integers. See proof.md.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Mask = __uint128_t;
constexpr Mask one = 1;
constexpr int window = 23;
long long leaves[4] = {}, extensions = 0, fifths = 0;

void require(bool test, const char* message) {
    if (!test) {
        std::cerr << "Failed: " << message << '\n';
        std::exit(1);
    }
}

int first(Mask bits) {  // called only on nonempty sets
    auto low = std::uint64_t(bits);
    return low ? std::countr_zero(low) : 64 + std::countr_zero(std::uint64_t(bits >> 64));
}

// Does adding label L complete a witness a < b < c < d < e <= cap?
// Then d+e=L, and b>0 since a+b>=0. The sign of a is unrestricted.
bool completes(Mask labels, int L, int cap) {
    for (int d = std::max(3, L-cap); 2*d < L; ++d) {
        int e = L-d;
        Mask common = (labels >> d) & (labels >> e) & ((one << d)-2);
        for (Mask cs = common; cs; cs &= cs-1) {
            int c = first(cs);
            Mask bs = common & (labels >> c) & ((one << c)-1);
            for (; bs; bs &= bs-1) {
                int b = first(bs);
                // Index by a+b. Its three translates must also be present.
                Mask sums = labels & (labels >> (c-b)) & (labels >> (d-b))
                                   & (labels >> (e-b));
                if (sums & ((one << (2*b))-1)) return true;
            }
        }
    }
    return false;
}

struct Extension {
    int k = 0, fixed = 0;
    std::array<int, 9> E{};   // increasing halves, ending at M
    std::array<int, 9> holes{};

    // If a completion avoids all 3+2 witnesses, can its odd holes
    // extend the first h entries of holes? A true return fails the test.
    bool possible(int h) {
        require(0 <= h && h < k && k <= 9, "odd-hole budget");
        int M = E[k-1], cap = std::max(64, 2*M-32);
        for (int i = 0; i < k-2; ++i)
        for (int j = i+1; j < k-1; ++j)
        for (int l = j+1; l < k; ++l) {
            int a = E[i], b = E[j], c = E[l];
            int x = a+b-c, y = a+c-b, z = b+c-a;
            if (z > cap) continue;
            for (int p = k-1; p >= 0; --p) {
                int u = E[p];
                int limit = std::min({u+x-1, 2*M+1-u-z, cap-u});
                // More than 3(k-1) eligible deviations cannot all be blocked.
                if (limit >= 6*(k-1)+2) return false;
                for (int w = 1+((x+u)&1); w <= limit; w += 2) {
                    int odd[] = {x+u-w, x+u+w, y+u-w, y+u+w, z+u-w, z+u+w};
                    bool blocked = false;
                    for (int v : odd)
                        for (int q = 0; q < h; ++q) blocked |= v == holes[q];
                    if (blocked) continue;
                    if (h == k-1) return false;
                    // This particular witness requires at least one new hole.
                    for (int v : odd) {
                        if (v < fixed) continue;
                        holes[h] = v;
                        bool fits = true;
                        for (int q = 1; q < k; ++q) {
                            int count = 0;
                            for (int s = 0; s <= h; ++s) count += holes[s] < 2*E[q];
                            if (count >= q) fits = false;
                        }
                        if (fits && possible(h+1)) return true;
                    }
                    return false;
                }
            }
        }
        return true;
    }
};

void inspect(Mask labels, int surplus) {
    Extension t;
    t.fixed = 2*window;
    int h = 0;
    for (int i = 0; i < window; ++i) {
        if (labels & (one << (2*i))) {
            require(t.k < 8, "more than eight even labels");
            t.E[t.k++] = i;
        }
        if (!(labels & (one << (2*i+1)))) t.holes.at(h++) = 2*i+1;
    }
    require(1 <= surplus && surplus <= 3 && t.k-h == surplus, "window surplus");
    require(t.k+surplus <= 9, "window shape");
    ++leaves[surplus];
    if (t.k < 5) return;
    ++t.k;
    for (int M = window; M < 104; ++M) {
        t.E[t.k-1] = M;
        ++extensions;
        require(!t.possible(h), "later even label");
    }
}

int z(int n) {
    int count = 0;
    for (int a = 1, b = 2; a <= n; ) {
        ++count;
        a += b;
        std::swap(a, b);
    }
    return count;
}

// n=0 enumerates the 23-pair window. Otherwise assume a least failure at n.
void visit(int n, int pairs, int surplus, Mask labels) {
    if (!n && pairs == window) return inspect(labels, surplus);
    require(!n || pairs < n, "small counterexample");
    int L = 2*pairs, cap = n ? n-1 : 64;
    for (unsigned choice = 0; choice < 4; ++choice) {
        int s = surplus + std::popcount(choice)-1;
        if (!n && s < 1) continue;
        if (n) {
            int left = n-pairs-1;
            int upper = left < 13 ? left : z(left);
            if (s+upper < z(n)+1) continue;
        }
        Mask next = labels;
        if (choice & 1) {
            next |= one << L;
            if (completes(next, L, cap)) continue;
        }
        if (choice & 2) {
            next |= one << (L+1);
            if (completes(next, L+1, cap)) continue;
        }
        visit(n, pairs+1, s, next);
    }
}

int main() {
    for (int n = 13; n <= 64; ++n) visit(n, 0, 0, 0);
    std::cout << "No least failure for 13 <= n <= 64.\n";
    visit(0, 0, 0, 0);
    std::cout << "Windows by surplus: " << leaves[1] << ' ' << leaves[2] << ' '
              << leaves[3] << ". Later even cases: " << extensions << ".\n";
    Extension t;
    t.k = 5;
    for (int M = window; M < 104; ++M) {
        t.E[4] = M;
        for (t.E[1] = 1; t.E[1] < M; ++t.E[1])
        for (t.E[2] = t.E[1]+1; t.E[2] < M; ++t.E[2])
        for (t.E[3] = t.E[2]+1; t.E[3] < M; ++t.E[3]) {
            ++fifths;
            require(!t.possible(0), "fifth even label");
        }
    }
    std::cout << "Fifth even cases: " << fifths << ". All checks passed.\n";
}
