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


def column_mass(n, length, mass):
    """Upper bound the weighted subset count in (D3), rounding up per term."""
    h = length-1
    d = n-length
    total = mass(length, length)
    top = bottom = 1
    for c in range(1, min(d, h)+1):
        top *= (h-c+1)*(d+(c-1)*h)
        bottom *= c*h*(d-c+1)
        value = mass(length+c, length+c)
        total += min(value, (value*top + bottom - 1)//bottom)
    return total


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

    # For each degree through 180 we sum a bound on the worst loss.
    # After 180 the budget is 8/(n*(n-1)).
    worst = 0

    def record(top, bottom):
        nonlocal worst
        if n <= 180:
            worst = max(worst, (SCALE*top + bottom - 1)//bottom)
        else:
            check(top * n*(n-1) <= 8*bottom, "joint", n)

    cutoff = 12 if n <= 180 else min(n//15, isqrt(9*n)//2)
    for m in range(cutoff+1, n//2+1):
        record(mass(0, m)*(n-m+1), choose[m]*(n-2*m+1))

    for length in range(3*n//4, isqrt(n-1), -1):
        q, r = divmod(n-length, length)
        count = (column_mass(n, length, mass) if n <= 180
                 else mass(length, min(n, 2*length-1)))
        left = count * comb(length+q, q) * (length+q+1)
        right = choose[length] * (length+q+1-r)
        v, w = length**2 + n, 2*length  # V = v/w
        if n <= 180:
            top, bottom = d[n] * v**n, unit * factorial(n) * w**n
            if left*bottom <= right*top:
                record(left, right)
            else:
                record(top, bottom)
        elif left*n*(n-1) > right*8:
            # The norm bound is increasing in L, so it covers all smaller L.
            if n <= EXACT:
                check(n*(n-1)*d[n]*v**n <= 8*unit*factorial(n)*w**n, "norm", n, length)
            else:
                check((n*(n-1)*p[n])**2 * double_factorial * v**(2*n) <=
                      (8*factorial(n))**2 * w**(2*n), "large norm", n, length)
            break
    return worst


def main():
    p, a, width = counts()
    unit, d = ceilings()
    loss = 0
    double = [1, 1]
    for n in range(2, LIMIT + 1):
        double[n % 2] *= n
        if n >= 54:
            loss += check_degree(n, p, a, width, unit, d, double[n % 2])
    print("Total from 54 through 180 at most", loss, "/", SCALE)
    check(loss <= 9500, "budget", loss)


if __name__ == "__main__":
    main()
