#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>

struct Ancestors {
    uint32_t earliest = UINT32_MAX;
    uint32_t count = 0;
    uint32_t depth = 0;
    uint32_t parents = 0;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const unsigned roots = std::stoul(argv[1]);
    if (roots < 1 || roots > 50000) return 2;
    const uint32_t limit = roots * roots;
    const uint32_t block = 1u << 16;
    const uint32_t ring = 2 * roots + 3;
    std::vector<Ancestors> pending(ring);
    std::vector<uint32_t> rem(block), divisors(block);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= roots; ++p) {
        bool prime = true;
        for (auto q : primes) {
            if (q * q > p) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }
    unsigned s = 1;
    std::cout << "root,parents,depth,earliest,ancestors\n";
    for (uint32_t lo = 1; lo <= limit; lo += block) {
        const uint32_t hi = std::min(limit + 1, lo + block);
        for (uint32_t n = lo; n < hi; ++n) {
            rem[n-lo] = n;
            divisors[n-lo] = 1;
        }
        for (auto p : primes) {
            if (p*p >= hi) break;
            for (uint32_t n = (lo + p - 1) / p * p; n < hi; n += p) {
                auto& v = rem[n-lo];
                unsigned exponent = 0;
                do { v /= p; ++exponent; } while (v % p == 0);
                divisors[n-lo] *= exponent + 1;
            }
        }
        for (uint32_t n = lo; n < hi; ++n) {
            if ((n & 1) == 0) continue;
            auto state = pending[n % ring];
            pending[n % ring] = Ancestors{};
            state.earliest = std::min(state.earliest, n);
            ++state.count;
            if (s*s == n) {
                std::cout << s << ',' << state.parents << ',' << state.depth << ','
                          << state.earliest << ',' << state.count << '\n';
                s += 2;
                continue;
            }
            const uint32_t next = n + divisors[n-lo] * (rem[n-lo] > 1 ? 2 : 1);
            if (next > limit) continue;
            auto& dest = pending[next % ring];
            dest.earliest = std::min(dest.earliest, state.earliest);
            dest.count += state.count;
            dest.depth = std::max(dest.depth, state.depth + 1);
            ++dest.parents;
        }
    }
}
