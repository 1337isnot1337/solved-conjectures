"""Exact interior and derangement checks for 54 <= n <= 3600. Standard library only."""
from math import comb, factorial, isqrt
from itertools import accumulate

EXACT = 900
LIMIT = 3600
SCALE = 100000


def check(value, *message):
    if not value:
        raise ArithmeticError(message)


def ceilings():
    """An upper bound on the norm sum, scaled by 2**20."""
    unit = 1 << 20
    root = [isqrt(k * unit**2) + 1 for k in range(EXACT + 1)]
    d = [unit] + [0] * EXACT
    for j in range(EXACT, 1, -1):
        for i in range(j, EXACT + 1):
            d[i] += (root[i - i % j] * d[i-j] + unit - 1) // unit
    return unit, d


def counts():
    """Pack the subset polynomials in a base exceeding their total mass."""
    p = [1] + [0] * LIMIT
    for j in range(2, LIMIT + 1):
        for i in range(j, LIMIT + 1):
            p[i] += p[i-j]
    width = max(p[:EXACT + 1]).bit_length() + EXACT // 2
    a = [1] + [0] * EXACT
    for j in range(2, EXACT + 1):
        for i in range(j, EXACT + 1):
            a[i] += a[i-j] + (a[i-j] << (j*width))
    return p, a, width


def binomials(n):
    row = [1]
    for i in range(n):
        row.append(row[-1] * (n-i) // (i+1))
    return row


def check_degree(n, p, a, width, unit, d, double_factorial):
    choose = binomials(n)
    if n <= EXACT:
        mask = (1 << width) - 1
        sums = [0]
        z = a[n]
        for _ in range(n+1):
            sums.append(sums[-1] + (z & mask))
            z >>= width
        check(z == 0 and sums[-1] <= p[n] << (n//2), "packing", n)

        def mass(lo, hi):
            return sums[hi+1] - sums[lo]
    else:
        phi = list(accumulate(binomials(n//2)))

        def mass(lo, hi):
            return p[n] * phi[min(hi, n-lo)//2]

    # For small defects, use a single bound on the sum of the two defects.
    cutoff = 12 if n <= 180 else min(n//15, isqrt(9*n)//2)
    for m in range(cutoff+1, n//2+1):
        check(mass(0, m) * n*(n-1)*(n-m+1) <= 8 * choose[m]*(n-2*m+1),
              "joint", n, m)

    # For each L, compare the subset count with the smoothed first-row hook factor.
    # The norm bound is increasing in L here, so check it only at the largest
    # L where the first test fails.
    def sufficient(num, den):
        for length in range(3*n//4, isqrt(n-1), -1):
            q, r = divmod(n-length, length)
            left = mass(length, min(n, 2*length-1)) * comb(length+q, q) * (length+q+1)
            right = choose[length] * (length+q+1-r)
            if left * den > right * num:
                v, w = length**2 + n, 2*length  # V = v/w
                if n <= EXACT:
                    g = 12*v*v - (v-w)**2
                    return ((den*d[n])**2 * g**n <=
                            (num*unit*factorial(n))**2 * (12*w*w)**n)
                return ((den*p[n])**2 * double_factorial * v**(2*n) <=
                        (num*factorial(n))**2 * w**(2*n))
        return True

    if n > 100:
        check(sufficient(8, n*(n-1)), "interior", n)
        return 0
    den = SCALE * n * (n-1)
    low, high = -1, SCALE
    while high - low > 1:
        mid = (low + high)//2
        if sufficient(8*SCALE + mid*n*(n-1), den):
            high = mid
        else:
            low = mid
    check(sufficient(8*SCALE + high*n*(n-1), den), "interior", n)
    return high


def main():
    p, a, width = counts()
    unit, d = ceilings()
    extra = 0
    double = [1, 1]
    for n in range(2, LIMIT + 1):
        double[n % 2] *= n
        if n >= 54:
            extra += check_degree(n, p, a, width, unit, d, double[n % 2])
        if n in (100, 180, 500, 900, 901, 1000, 2000, 3000):
            print(n, extra, flush=True)
    print("Total excess over 8/(n(n-1)) at most", extra, "/", SCALE)
    check(extra <= 21000, "excess", extra)


if __name__ == "__main__":
    main()
