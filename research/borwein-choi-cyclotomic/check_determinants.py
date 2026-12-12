"""Finite arithmetic tests for two-small.md and determinants.md.

This script does not test equidistribution or prove a cutoff for prime factors.
Run with Python 3.12 and no assertion-disabling flags.
"""

from functools import cache
from itertools import combinations
from math import gcd, prod


def check(ok):
    if not ok:
        raise AssertionError


def units(n):
    return [i for i in range(n) if gcd(i, n) == 1]


def phase_checks():
    count = 0
    for rough in [11, 13, 11 * 13, 17**2]:
        for c in (1, 3, 5, 9, 15, 25, 45):
            u = c * rough
            for v in (3, -5, 7, -9, 11, -13, 31, 67, 251):
                if gcd(u, v) != 1:
                    continue
                x = pow(2 * v, -1, u)
                high = pow(2 * c * v, -1, rough)
                low = pow(2 * rough * v, -1, c)
                check((rough * low + c * high - x) % u == 0)
                for n in (1, 2, 3, 4, 7, 12):
                    for s in units(c):
                        r = n * ((s * pow(v, -1, c)) % c)
                        # s = -k/U mod c. Test all slots in this period.
                        k = -s * rough
                        zeros = [i for i in range(n * c)
                                 if (i + 2 * k * low * n) % (c * n) == 0]
                        check(zeros == [r])
                        count += 1
    return count


def divide(f, g):
    """Bit polynomials over F_2."""
    q = 0
    while f.bit_length() >= g.bit_length():
        shift = f.bit_length() - g.bit_length()
        q ^= 1 << shift
        f ^= g << shift
    return q, f


@cache
def cyclotomic(n):
    f = (1 << n) | 1
    for d in range(1, n):
        if n % d == 0:
            f, r = divide(f, cyclotomic(d))
            check(r == 0)
    return f


@cache
def column(n, c, v):
    """Evaluate X^(n/c * s/v) modulo Phi_n for every unit s modulo n."""
    check(n % c == 0)
    m = cyclotomic(n)
    d = m.bit_length() - 1
    inv = pow(v, -1, c)
    return sum(divide(1 << ((s * inv % c) * (n // c)), m)[1] << (d * j)
               for j, s in enumerate(units(n)))


def add_to_basis(pivots, x):
    while x:
        i = x.bit_length()
        if i not in pivots:
            pivots[i] = x
            return True
        x ^= pivots[i]
    return False


def root_checks():
    count = 0
    for p, q in [(3, 5), (3, 7), (5, 7), (3, 11), (5, 11), (3, 13)]:
        for e, f in [(1, 0), (2, 0), (1, 1), (2, 1), (1, 2)]:
            a = p**e * q**f
            if a > 105:
                continue
            # Test even in the presence of every proper divisor term.
            pivots = {}
            for d in range(1, a):
                if a % d == 0:
                    for v in units(d):
                        add_to_basis(pivots, column(a, d, v))
            rank = sum(add_to_basis(pivots, column(a, a, v)) for v in units(a))
            expected = prod(len(units(r**j)) - len(units(r**(j - 1)))
                            for r, j in [(p, e), (q, f)] if j)
            check(rank == expected)
            count += 1
    # Multiplicity at each primitive odd part, including even periods.
    for delta in range(1, 100):
        high = delta & -delta
        z = cyclotomic(delta // high)
        for c in range(1, delta + 1):
            f = (1 << c) | 1
            order = 0
            while True:
                f, r = divide(f, z)
                if r:
                    break
                order += 1
            check((order >= high) == (c == delta))
    return count


def prime_slots():
    count = 0
    for p in range(3, 98, 2):
        if any(p % d == 0 for d in range(2, p)):
            continue
        for missing in range(p):
            used = set(range(p)) - {missing}
            gaps = {v - u for u, v in combinations(sorted(used), 2)
                    if 2 * (v - u) > p}
            if p >= 7:
                check(gcd(*gaps) == 1)
            if p == 5:
                check(gaps == {3} if missing in (0, 4) else 4 in gaps)
            if p == 3:
                check(not gaps or gaps == {2})
            count += 1
        for e in range(2, 6):
            a = p**e
            gap = max(2**j for j in range(p.bit_length()) if 2**j < p)
            check(a < 2 * gap * (a // p) < 2 * a)
            count += 1
    return count


def two_prime_slots():
    """List actual arrays on all short intervals in the three residual cases."""
    counts = {}
    for p, q in [(3, 5), (3, 7), (5, 7)]:
        a = p * q
        counts[a] = [0, 0]
        # Dividing by U permutes the rows and columns and normalizes the step to 2.
        for start in range(a):
            possible = [(start + 2 * j) % a for j in range((a + 2) // 3)
                        if gcd(start + 2 * j, a) == 1]
            for mask in range(1, 1 << len(possible)):
                counts[a][0] += 1
                used = [v for j, v in enumerate(possible) if mask >> j & 1]
                rows = [sum(1 << (v % q) for v in used if v % p == i)
                        for i in units(p)]
                if any((x ^ rows[0]) not in (0, (1 << q) - 2) for x in rows):
                    continue
                counts[a][1] += 1
                check(a == 15 and len(used) == 4 and (used[-1] - used[0]) % a == 8)
                # Determinant gap 8 rules out c=3. Allow all remaining lower terms
                # including those of order nine, and test the exact root equation.
                pivots = {}
                for c in (1, 5, 9):
                    for v in units(c):
                        add_to_basis(pivots, column(45, c, v))
                val = 0
                for v in used:
                    val ^= column(45, 15, v)
                check(add_to_basis(pivots, val))
    check(counts[15][1] > 0)
    return counts


if __name__ == "__main__":
    print("shifted crossings", phase_checks())
    print("root ranks", root_checks(), "pole comparisons", 99 * 100 // 2)
    print("prime and prime power slots", prime_slots())
    print("short arrays [total, mixed differences vanish]", two_prime_slots())
