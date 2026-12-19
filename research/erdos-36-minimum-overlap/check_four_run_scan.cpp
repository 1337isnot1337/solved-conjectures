// Exact enumeration for the three-distance exchange on opposite solid-ended words.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <utility>

using Bits = std::uint64_t;
constexpr int max_length = 36;
using Counts = std::array<int, max_length>;

int peak_with_run_four(Bits red, Bits blue, int length, Counts& counts) {
    int peak = 0, run = 0, longest = 0;
    for (int k = 1; k < length; ++k) {
        int c = std::popcount(red & (blue >> k));
        counts[k] = c;
        if (c > peak) {
            peak = c;
            longest = run = 1;
        } else {
            run = c == peak ? run + 1 : 0;
            longest = std::max(longest, run);
        }
    }
    return longest == 4 ? peak : 0;
}

int exchange_margin(Bits red, int length, int peak) {
    Counts a{}, g{};
    for (int i = 0; i < length; ++i) a[i] = (red >> i) & 1;
    for (int i = 0; i < length; ++i) {
        g[i] = 7 * a[i];
        for (auto [s,w] : {std::pair{1,1}, std::pair{2,2}, std::pair{length-1,1}}) {
            if (i >= s) g[i] += w * (a[i-s] - a[i]);
            if (i+s < length) g[i] += w * (a[i+s] - a[i]);
        }
    }
    int mass = 0, worst = 0;
    for (int i = 0; i < length; ++i) {
        if (g[i] < 0 || g[i] > 7) std::abort();
        mass += g[i];
    }
    if (mass != 7 * length / 2) std::abort();
    for (int k = 1-length; k < length; ++k) {
        int sum = 0;
        for (int i = std::max(0,-k); i < std::min(length,length-k); ++i)
            sum += g[i] * (7 - g[i+k]);
        worst = std::max(worst, sum);
    }
    return 49 * peak - worst;
}

bool passes_endpoint_test(Bits a, Bits b, int length, int m, const Counts& pos, const Counts& neg) {
    Bits red = 0, blue = 0;
    for (int k = 1; k < length; ++k) {
        if (pos[k] == m) { red |= a & (b >> k); blue |= b & (a << k); }
        if (neg[k] == m) { red |= a & (b << k); blue |= b & (a >> k); }
    }
    int r=std::popcount(red), s=std::popcount(blue);
    return m*(r+s) <= r*s;
}

int main() {
    int checked=0, endpoint=0, least=std::numeric_limits<int>::max();
    // The two fixed red and two fixed blue endpoint cells require L >= 4.
    // A four-member maximizing run on either side requires L >= 6.
    for (int length = 6; length <= max_length; length += 2) {
        const Bits mask=(Bits{1}<<length)-1, stop=Bits{1}<<(length-4);
        Bits mid=(Bits{1}<<(length/2-2))-1;
        int at_length=0;
        while (mid < stop) {
            Bits a=(mid<<2)|3, b=mask^a;
            // Next integer of the same population count, in increasing order.
            Bits step=mid & -mid, next=mid+step;
            mid=next | ((mid^next)>>(std::countr_zero(step)+2));
            Counts pos,neg;
            int m=peak_with_run_four(a,b,length,pos);
            if (!m || peak_with_run_four(b,a,length,neg)!=m) continue;
            ++at_length;
            endpoint+=passes_endpoint_test(a,b,length,m,pos,neg);
            least=std::min(least,exchange_margin(a,length,m));
        }
        checked+=at_length;
        std::cout << length << " cells: " << at_length << '\n' << std::flush;
    }
    std::cout << "Words " << checked << ", endpoint passes " << endpoint
              << ", least margin in units of 1/49: " << least << '\n';
    return checked==10940 && endpoint==7474 && least==2 ? 0 : 1;
}
