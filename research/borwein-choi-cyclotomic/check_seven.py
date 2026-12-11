"""Check the group bound independently by enumerating abstract prime supports.

We forget the sizes of h and d, allowing every other prime in G as a
distance. For the free primes we retain only the lower bound seven and
the lower bound nineteen if the prime alone is required. The witness
ratio is decreasing in each prime, including those left unrestricted.
"""

from fractions import Fraction
from itertools import combinations


def subsets(s):
    for i in range(len(s) + 1):
        for part in combinations(sorted(s), i):
            yield frozenset(part)


def cost(S, T):
    # Count one direction. The ranks refer to primes in S only.
    assert T and T <= S
    result = Fraction(1)
    for r, p in zip(sorted(S), (7, 11, 13, 17, 19, 23, 29)):
        if r in T:
            result /= (max(p, 19) if len(T) == 1 else p) - 3
        else:
            result *= Fraction(p - 2, p - 3)
    return result


def check():
    # q is fixed by symmetry. e is the upper divisor at the even end.
    # The q-free members must meet each of three prescribed disjoint pairs.
    q = 0
    primes = frozenset(range(7))
    pairs = ({1, 2}, {3, 4}, {5, 6})
    upper = [x for x in subsets(primes) if q in x or all(x & u for u in pairs)]
    lower = [x for x in subsets(primes) if q in x and len(x) >= 3]
    groups = 0
    bounds = {}
    for G in lower:
        for e in upper:
            if len(e) < 2 or len(G & e) != 1:
                continue
            S = primes - G - e
            # Enumerate f explicitly. Its prime in G determines the distance.
            # Keep supersets too since a single-prime distance has a stricter bound.
            by_distance = {}
            for f in upper:
                if f & e or len(f & G) != 1 or len(f) < 2:
                    continue
                by_distance.setdefault(f & G, []).append(f - G)
            if not by_distance:
                continue
            groups += 1
            assert 1 <= len(S) <= 3
            ratio = Fraction(0)
            for d, options in by_distance.items():
                for T in options:
                    assert T and (len(T) >= 2 or d == {q})
                    ratio += 2 * cost(S, T)
            assert ratio <= Fraction(1, 2)
            bounds[len(S)] = max(bounds.get(len(S), 0), ratio)
    assert set(bounds) == {1, 2, 3}
    print(f"{groups} nonempty abstract groups")
    for m in sorted(bounds):
        print(f"m={m}   maximum upper bound {bounds[m]}")


if __name__ == "__main__":
    check()
