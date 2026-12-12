#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using Int = std::int64_t;

bool odd(Int r, Int q, Int k) {
    const Int n = q+1, mask = q-1-k;
    const Int free = k & (k-1); // fix the least selected sign at +
    bool parity = false;
    for (Int a = free;; a = (a-1) & free) {
        Int b2 = (mask + r*(k-2*a)) % n;
        if (b2 < 0) b2 += n;
        const Int b = (b2 + (b2 % 2)*n)/2;
        if ((b & mask) == b) parity = !parity;
        if (!a) break;
    }
    return parity;
}

int main() {
    for (int m = 4; m <= 24; m += 2) {
        const Int q = Int(1) << m, n = q+1;
        std::vector<Int> tests{1};
        for (int j = 1; j <= m/2; ++j) tests.push_back(1+(Int(1)<<j));
        for (int j = 2; j < m; ++j)
            for (int i = 1; i < j; ++i)
                tests.push_back(1+(Int(1)<<i)+(Int(1)<<j));
        for (Int k = 1; k < std::min<Int>(q-1, 256); k += 2)
            if (__builtin_popcountll(k) > 3) tests.push_back(k);
        int candidates = 0, known = 0, other = 0;
        Int latest = 0;
        for (Int r = 2; r < q; r += 2) {
            if (std::gcd(r, n)!=1 || std::gcd(r-1, n)!=1 || std::gcd(r+1, n)!=1) continue;
            ++candidates;
            bool reject = false;
            for (Int k : tests) {
                if (odd(r, q, k)) {
                    reject = true;
                    latest = std::max(latest,k);
                    break;
                }
            }
            bool predicted = false;
            for (int i = 1; i < m; ++i) {
                Int h = (r-1)*(Int(1)<<i);
                if ((h-(r+1))%n == 0 || (h+(r+1))%n == 0) {
                    predicted = std::gcd(i, m)>1;
                    break;
                }
            }
            if (predicted) {
                if (reject) return 2;
                ++known;
            } else if (!reject) {
                if (other < 5) std::cout<<"extra m="<<m<<" r="<<r<<'\n';
                ++other;
            }
        }
        std::cout<<m<<' '<<candidates<<' '<<known<<' '<<other<<' '<<latest<<std::endl;
    }
}
