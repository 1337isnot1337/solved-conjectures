// Check the necessary parity condition for j > 1. See SIEVE.md.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Int = std::int64_t;

bool power(Int x) {
    return x > 0 && (x & (x-1)) == 0;
}

// k is nonempty and proper. Count sign assignments modulo simultaneous reversal.
bool odd(Int r, Int q, Int k) {
    const Int n = q+1, mask = q-1-k;
    const Int free_bits = k & (k-1); // least selected sign is positive
    bool parity = false;
    for (Int a = free_bits;; a = (a-1) & free_bits) {
        Int twice_b = (mask + r*(k-2*a)) % n;
        if (twice_b < 0) twice_b += n;
        const Int b = (twice_b + (twice_b % 2)*n)/2;
        if ((b & mask) == b) parity = !parity;
        if (!a) return parity;
    }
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
    std::cout << "m candidates sparse_survivors known_e power_r exceptional\n";
    for (int m=4; m<=24; m+=2) {
        const Int q = Int(1)<<m, n = q+1;
        std::vector<Int> tests{1};
        for (int j=1; j<=m/2; ++j) tests.push_back(1+(Int(1)<<j));
        for (int j=2; j<m; ++j)
            for (int i=1; i<j; ++i)
                tests.push_back(1+(Int(1)<<i)+(Int(1)<<j));
        int candidates=0, survivors=0, known=0, powers=0, other=0;
        for (Int r=2; r<q; r+=2) {
            if (std::gcd(r,n)!=1 || std::gcd(r-1,n)!=1 || std::gcd(r+1,n)!=1)
                continue;
            ++candidates;
            if (std::any_of(tests.begin(),tests.end(),[=](Int k){return odd(r,q,k);}))
                continue;
            ++survivors;
            const Int e = (r+1)*inverse(r-1,n)%n;
            if (power(e) || power(n-e)) {
                ++known;
                continue;
            }
            if (power(r)) {
                ++powers;
                continue;
            }
            const Int ri = inverse(r,n);
            if (r*ri%n!=1 || (r-1)*e%n!=r+1) return 2;
            bool reject=false;
            for (Int i=0; i<q/2; ++i) {
                const Int a = (i*2654435761LL) % (q/2);
                const Int k = a ^ ((a+1)*e%n-1);
                if (k==0 || k==q-1) return 3;
                if (__builtin_popcountll(k)*2 <= m ? odd(r,q,k) : odd(ri,q,q-1-k)) {
                    reject=true;
                    break;
                }
            }
            if (!reject) {
                std::cerr << "unresolved m=" << m << " r=" << r << '\n';
                ++other;
            }
        }
        std::cout << m << ' ' << candidates << ' ' << survivors << ' '
                  << known << ' ' << powers << ' ' << other << std::endl;
        if (other) return 1;
    }
}
