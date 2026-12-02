"""Reproduce the finite checks in the #782 research handoff."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
from math import inf, isqrt, log, log2, prod


def valuation(n, p):
    if not n:
        return inf
    exponent = 0
    while n % p == 0:
        n //= p
        exponent += 1
    return exponent


def entropy(counts):
    total = sum(counts.values())
    return sum(n / total * log2(total / n) for n in counts.values())


def check_valuation_entropy():
    inputs = [
        (0, ()), (7, (0, 0)), (-6, (1, 2, 3, 4)),
        (-120, (0, 8, 9, 25, 49, 64, 81)),
        (1, tuple(2**i for i in range(13))),
        (0, tuple(3**(5*i) for i in range(10))),
        (-500, (2, -2, 2, -2, 75, -75, 250, 1, 9)),
    ]
    for start, steps in inputs:
        sums = [start]
        for h in steps:
            sums += [s+h for s in sums]
        for p in (2, 3, 5, 7, 11):
            counts = Counter(valuation(s, p) for s in sums)
            tail = len(sums)
            for j, v in enumerate(sorted(counts), 1):
                delta = Fraction(tail, len(sums))
                assert j <= 28 / delta**2 * (1 + log2(1 / delta))
                tail -= counts[v]
            assert entropy(counts) < 14
    entropy_bound = log2(5) + 1.25 * (log2(28) + 2/log(2) + log2(1 + 1/log(2)))
    assert entropy_bound < 14
    print(f"Valuation distributions checked: {len(inputs)*5}. Analytic bound: {entropy_bound:.6f} bits.")


def check_elliptic_faces():
    branches = Counter()
    for start, edges in [(1, (528, 840, 840)), (100, (2400, 4389, 8736))]:
        for u, v, w in permutations(edges):
            if u == v:
                continue
            r, s = Fraction(v, u), Fraction(w, u)
            branch = {0, -1, -r, -1-r}
            branches[len(branch | {b-s for b in branch})] += 1
            for a in (start, start+w):
                values = (a, a+u, a+v, a+u+v)
                assert all(isqrt(t)**2 == t for t in values)
                x = Fraction(a, u)
                y = Fraction(prod(map(isqrt, values)), u*u)
                t = r*(x+1+r)/x
                z = r*(1+r)*y/(x*x)
                assert z*z == t*(t+1)*(t+r*r)
    assert branches == {6: 4, 8: 6}
    print(f"Elliptic branch counts in ordered examples: {dict(branches)}.")


def check_small_roots():
    starts = defaultdict(list)
    for y in range(1, 221):
        for x in range(y):
            starts[y*y-x*x].append(x*x)
    rectangles = proper = 0
    for h, values in starts.items():
        values.sort()
        members = set(values)
        for i, a in enumerate(values):
            for j in range(i+1, len(values)):
                b = values[j]
                for c in values[j:]:
                    e = b+c-a
                    if e not in members:
                        continue
                    face = {a, b, c, e}
                    upper = [isqrt(t+h)+isqrt(t) for t in face if 2*t >= a+e]
                    assert 2*len(upper) >= len(face)
                    assert max(upper)**2 <= 2*min(upper)**2
                    assert all(h % u == 0 for u in upper)
                    rectangles += 1
                    proper += len(face | {x+h for x in face}) == 8
    assert (len(starts), rectangles, proper) == (13739, 23, 9)
    print(f"Roots 0–220: {rectangles} rectangles with a marked shift, {proper} proper.")


def check_two_prime_scan():
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
    shifts = 0
    for p, q in combinations(primes, 2):
        for a in range(1, 16):
            for b in range(1, 16):
                h = p**a * q**b
                values = []
                for i in range(a+1):
                    for j in range(b+1):
                        u = p**i*q**j
                        v = h//u
                        if u <= v and (v-u) % 2 == 0:
                            values.append(((v-u)//2)**2)
                seen = set()
                for i, v in enumerate(values):
                    for w in values[i:]:
                        assert v+w not in seen, (h, v+w)
                        seen.add(v+w)
                shifts += 1
    assert shifts == 23625
    print(f"Two-prime shifts checked: {shifts}. No additive rectangle in these fibers.")


if __name__ == "__main__":
    check_valuation_entropy()
    check_elliptic_faces()
    check_small_roots()
    check_two_prime_scan()
