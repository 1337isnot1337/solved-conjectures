#include <array>
#include <cmath>
#include <iostream>
#include <vector>

int main() {
    constexpr int upper_root = 2048;
    constexpr int limit = (upper_root + 1) * (upper_root + 1);
    std::vector<unsigned short> divisors(limit + 1);
    for (int d = 1; d <= limit; ++d)
        for (int n = d; n <= limit; n += d)
            ++divisors[n];
    std::vector<int> owners(limit + 1, -1);
    std::vector<int> siblings(upper_root + 1);
    for (int s = 1; s <= upper_root; ++s) {
        const int y = s*s + divisors[s*s];
        if (owners[y] != -1 || y >= (s+1)*(s+1)) return 1;
        owners[y] = s;
    }
    for (int n = 1; n <= limit; ++n) {
        const int y = n + divisors[n];
        if (y > limit || owners[y] < 0) continue;
        const int s = owners[y];
        if (n > s*s) ++siblings[s];
    }
    for (int s = 1; s <= 80; ++s) {
        const int y = s*s + divisors[s*s];
        int brute = 0;
        for (int n = s*s+1; n < y; ++n) {
            int dcount = 0;
            for (int d = 1; d*d <= n; ++d)
                if (n%d == 0) dcount += d*d == n ? 1 : 2;
            brute += n+dcount == y;
        }
        if (brute != siblings[s]) return 2;
    }
    for (int parity = 0; parity <= 1; ++parity) {
        std::array<int, 4> totals{};
        int max_s = 0;
        for (int s = 1025; s <= upper_root; ++s) {
            if (s%2 != parity) continue;
            for (int k = 0; k < 4; ++k) totals[k] += siblings[s] >= k;
            if (siblings[s] > siblings[max_s]) max_s=s;
        }
        std::cout << "parity " << parity;
        for (int c: totals) std::cout << ' ' << c;
        std::cout << " max " << max_s << ' ' << siblings[max_s] << '\n';
    }
}
