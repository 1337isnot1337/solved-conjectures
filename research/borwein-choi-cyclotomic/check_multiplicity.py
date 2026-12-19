"""Finite checks for multiplicity.md, independent of polynomial construction.

Prime labels stand only for divisibility in check_profiles. The exceptions
in which a prime is assigned its actual size are checked separately.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm, prod


def check_residues():
    cases = 0
    for p in (3, 5, 7, 11):
        for B in (1, 2):
            mod = p**B
            for h in range(mod):
                for i, j in product(range(B+1), repeat=2):
                    if p**min(i, j) != gcd(h, mod):
                        continue
                    positions = [k for k in range(mod) if gcd(k, mod) == p**i]
                    witness = sum(gcd(2*k+h, mod) == p**j and
                                  gcd(k+h, mod) in (gcd(h, mod), 3*gcd(h, mod))
                                  for k in positions)
                    assert witness > 0
                    m = B - max(i, j)
                    for sign in (-1, 1):
                        ks = [k for k in positions if gcd(k+sign*h, mod) == p**j]
                        for t in range(m+1):
                            # Max over d of the number giving the prescribed
                            # initial digits in 2k+sign*d, with no size test.
                            if t:
                                period = p**(max(i, j)+t)
                                num = max(Counter(2*k % period for k in ks).values())
                            else:
                                num = len(ks)
                            if not m:
                                bound = 1
                            elif i != j:
                                bound = F(1, p-1) if t else 1
                            elif p == 3:
                                bound = 1 if m == 1 else (F(1, 2) if t == 2 else F(3, 2))
                            else:
                                bound = F(1, (p-3)*p**(t-1)) if t else F(p-2, p-3)
                            assert F(num, witness) <= bound, (p, B, h, i, j, sign, t)
                            cases += 1
    return cases


# Give each prime label a profile of exponents in G, e and f, and
# indicate whether it belongs to Q. Sort identical-multiplicity labels.
labels = (3, 5, 7, 11, 13, 17)


def profiles(power, size):
    possible = [(i, j, k, q) for i, j, k in product(range(power+1), repeat=3)
                for q in range(1 + int(i > 0))]
    return combinations_with_replacement(possible, size)


@cache
def factors(n):
    return tuple(p for p in labels if n % p == 0)


@cache
def omega(n):
    return len(factors(n)) + sum(n % (p*p) == 0 for p in factors(n))


@cache
def delete(n, count):
    return [prod(p*p if n % (p*p) == 0 else p for p in factors(n) if p not in subset)
            for subset in combinations(factors(n), count)]


def check_profiles():
    seen = Counter()
    for repeats in (1, 2):
        primes = labels[:7-repeats]
        M = prod(primes)*prod(primes[:repeats])
        for a, b in product(profiles(2, repeats), profiles(1, 7-2*repeats)):
            G, e, f, Q = [prod(p**v for p, v in zip(primes, col))
                          for col in zip(*(a+b))]
            h, d, c = gcd(G, e), gcd(G, f), gcd(e, f)
            if h % d == 0 or d % h == 0 or c % h == 0 or c % d == 0:
                continue
            if any(gcd(x, Q) == 1 and len(factors(x)) < 3 for x in (e//c, f//c)):
                continue
            V, L = e//h, M//lcm(G, e)
            z = gcd(V, f//d)
            R = f//(d*z)
            assert c == z*gcd(h, d) and L % R == 0
            g, v, m = omega(G), omega(V), omega(L)
            assert g+v+m == 7
            if V == 1 or f == d:
                continue
            required = [x for jump in (e, f) if gcd(jump, Q) == 1
                        for x in delete(jump, 2)]
            if Q > 1:
                if R == 1 or V == z:  # a > h^2
                    continue
                outside = G//gcd(G, Q*Q)
                if len(factors(outside)) < 2:
                    continue
                required.extend(delete(outside, 1))
            # Every required product is at least h. A divisor of c
            # or a proper divisor of h or d would be too small.
            if any(c % x == 0 or (x != h and h % x == 0) or
                   (x != d and d % x == 0) for x in required):
                continue
            if Q == 1:
                assert repeats == 1
                if omega(e) == 3:
                    assert c == 1 and omega(h) == 1 and m in (2, 3)
                    assert len(factors(R)) >= 2
                    if m == 3:
                        assert omega(G//h) == 1
                    if len(factors(d)) == 2:
                        assert len(factors(f)) == 4
                    elif omega(d) == 2:
                        assert len(factors(f)) == 3 and gcd(R, d) == 1
                else:
                    D = G//h
                    assert omega(e) == 4 and R == L and f//c == D*L
                    assert len(factors(D*L)) == 3 and m in (1, 2)
                    if gcd(h, d) != 1:
                        assert d == c*D and omega(h//c) == 1 and omega(D) == 1
                    if omega(D) == 2:
                        assert len(factors(f)) == 4
                seen['free'] += 1
                continue
            assert 3 <= g <= 5 and 1 <= m <= 3
            if m == 3:
                assert h == Q and omega(d) == 1 and len(factors(R*d)) >= 3
            if z == 1:
                seen['common, z=1'] += 1
                continue
            assert omega(z) == 1
            if m == 2:
                assert g == 3 and h == Q and R == L and len(factors(d*R)) == 3
            elif g == 3:
                assert d == Q and omega(h) == 1
            else:
                assert g == len(factors(G)) == 4
                if omega(Q) == 2:
                    assert h*d == Q
                elif h % Q == 0:
                    assert gcd(h, d) == 1 and omega(d) == 2 and len(factors(f)) == 4
                else:
                    assert d % Q == 0 and gcd(h, d) == 1 and omega(h) == 2
                    assert len(factors(e)) == 4 and len(factors(G*e)) == 6
            seen['common, z>1'] += 1
    return seen


if __name__ == '__main__':
    print('Residue bounds:', check_residues(), flush=True)
    print('Support splits:', dict(check_profiles()))
