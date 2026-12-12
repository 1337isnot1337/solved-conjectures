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

Int inverse(Int a, Int n) {
    Int u=1, v=0, b=n;
    while (b) {
        const Int c=a/b;
        a-=b*c;
        u-=v*c;
        std::swap(a,b);
        std::swap(u,v);
    }
    return (u+n)%n;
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
        int later = 0;
        Int hardest = 0;
        for (Int r = 2; r < q; r += 2) {
            if (std::gcd(r, n)!=1 || std::gcd(r-1, n)!=1 || std::gcd(r+1, n)!=1) continue;
            ++candidates;
            bool reject = false;
            for (Int k : tests) {
                if (odd(r, q, k)) {
                    reject = true;
                    break;
                }
            }
            if (reject) continue;
            ++later;
            const Int e = (r+1)*inverse(r-1,n)%n;
            const Int ri = inverse(r,n);
            const Int e0 = std::min(e,n-e);
            if ((e0 & (e0-1)) == 0 && std::gcd(__builtin_ctzll(e0),m)>1) {
                ++known;
                continue;
            }
            for (Int a=0; a<q/2; ++a) {
                Int k = a ^ ((a+1)*e%n-1);
                if (__builtin_popcountll(k)*2 <= m ? odd(r,q,k) : odd(ri,q,q-1-k)) {
                    hardest = std::max(hardest,a);
                    reject=true;
                    break;
                }
            }
            if (!reject) {

                if (other < 5) std::cout<<"extra m="<<m<<" r="<<r<<'\n';
                ++other;
            }
        }
        std::cout<<m<<' '<<candidates<<' '<<known<<' '<<other<<' '<<later<<' '<<hardest<<std::endl;
    }
}
