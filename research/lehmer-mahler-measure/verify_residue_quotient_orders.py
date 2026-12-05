"""Exact checks of the cyclotomic index prefix and torsion closed-walk bound."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm, prod

from verify_prime_time_power_order_growth import index, valuation
from verify_ramified_power_order_multiplicities import split_polynomial


def divisors(n):
    return [k for k in range(1, n + 1) if n % k == 0]


def test_prefix(p, coefficients, orders, ramification_bound):
    @lru_cache(maxsize=None)
    def primitive(n):
        if n == 1:
            return 0
        return valuation(index(coefficients, n), p) - sum(
            primitive(k) for k in divisors(n) if k < n
        )

    q = p
    while q - q // p <= ramification_bound:
        q *= p
    expected = Counter(orders)
    for m in range(1, max(orders) + 3):
        if m % p:
            assert primitive(q * m) == expected[m], (p, q, m)
    return sum(m % p != 0 for m in range(1, max(orders) + 3))


def finite_order(x, p):
    return next(k for k in range(1, p) if pow(x, k, p) == 1)


def check_prefixes():
    count = 0
    for p, roots in [(3, [1, 1, -1, -1]), (5, [1, 1, -1, -1]),
                     (5, [1, -1, 2, -2]), (7, [1, 2, 3, 4])]:
        coeffs = split_polynomial(roots)
        coeffs[1] += p
        orders = [finite_order(x * pow(y, -1, p) % p, p)
                  for x, y in combinations(roots, 2)]
        count += test_prefix(p, coeffs, orders, max(Counter(roots).values()))

    # At two this Salem family reduces to (X^t - 1)^(2^v) for d=2^v t.
    # Use the native residue multiplicity itself to bound ramification.
    for d in (4, 6, 10):
        p = 2
        coeffs = [1] + [-4] + [0] * (d - 3) + [-4, 1]
        t = d
        while t % p == 0:
            t //= p
        exponents = list(range(t)) * (d // t)
        orders = [t // gcd(t, i - j) for i, j in combinations(exponents, 2)]
        count += test_prefix(p, coeffs, orders, d // t)
    return count


def check_walks():
    checked = 0
    for n in range(1, 9):
        modulus = lcm(*range(1, n + 1))
        available = [i for i in range(modulus) if modulus // gcd(i, modulus) <= n]
        walks = Counter({0: 1})
        for k in range(1, 7):
            next_walks = Counter()
            for x, total in walks.items():
                for a in available:
                    next_walks[(x + a) % modulus] += total
            walks = next_walks
            if k % 2 or n > 6 and k > 4:
                continue
            overcount = sum(prod(orders) // lcm(*orders)
                            for orders in product(range(1, n + 1), repeat=k))
            assert walks[0] <= overcount
            # Nonuniform atoms, including labels with repeated residues.
            weights = [1 + (i % 4) for i in range(0, modulus, max(1, modulus // 19))]
            sites = list(range(0, modulus, max(1, modulus // 19)))
            total = sum(weights)
            edges = sum(weights[i] * weights[j]
                        for i, x in enumerate(sites) for j, y in enumerate(sites)
                        if modulus // gcd(x-y, modulus) <= n)
            assert edges ** k <= max(weights) ** (k - 1) * total ** (k + 1) * walks[0]
            checked += 1
    return checked


if __name__ == "__main__":
    print("Exact primitive prefix comparisons:", check_prefixes())
    print("Finite closed-walk and weighted-density tests:", check_walks())
