"""Finite stress tests for the general linear-perfection proof.

Only standard-library integer and rational arithmetic. These test particular
counts and boundary cases, not the asymptotic existence assertions.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def concentrated_projections():
    """Small pair probabilities need not bound a three-choice probability."""
    length = 4
    cases = 0
    for n in range(2, 9):
        bad = [p for p in product(range(n), repeat=length)
               if sum(p[:3]) % n == 0]
        assert len(bad) == n**3
        for j in range(1, 4):
            for coords in combinations(range(length), j):
                counts = Counter(tuple(p[i] for i in coords) for p in bad)
                for z in product(range(n), repeat=j):
                    conditional = F(counts[z], n**(length-j))
                    if coords == (0, 1, 2):
                        assert conditional == int(sum(z) % n == 0)
                    else:
                        assert conditional == F(1, n)
                    cases += 1
    return cases


def disjoint_certificates():
    """Test two-slot witnesses at a fixed pair, including repeated values.

    0 and 1 are the prescribed colors in the first two positions.
    The missing tuples are the two orders of 2 and 3 in the remaining pair.
    """
    domain = range(4)
    s = 3
    pairs = tuple(permutations(range(s), 2))
    samples = tuple(product(domain, repeat=s))
    missing = {(2, 3), (3, 2)}
    total = 0
    conditional = defaultdict(int)
    for left, right in product(samples, repeat=2):
        choices = [tuple((left[i], right[j]) in missing for j in range(s))
                   for i in range(s)]
        y = sum(map(sum, choices))
        disjoint = sum(choices[i][j] and choices[k][l]
                       for i, k in pairs for j, l in pairs)
        assert disjoint >= y * max(0, y - 2*s + 1)
        total += disjoint
        conditional[left[0]] += disjoint
    density = F(len(missing), len(domain)**2)
    assert F(total, len(samples)**2) == len(pairs)**2 * density**2
    for x in domain:
        p = F(sum(a == x for a, _ in missing), len(domain))
        expected = len(pairs)**2 * ((1-F(2, s))*density**2 + F(2, s)*p*density)
        assert F(conditional[x]*len(domain), len(samples)**2) == expected
    return len(samples)**2


def split_masses():
    """Check the residual charges in CLEANUP for every split of small supports."""
    cases = 0
    n = 3
    for j in range(1, 7):
        full = tuple((i*i+1) % n for i in range(j))
        for old in product((False, True), repeat=j):
            k = sum(old)
            target = tuple(x for x, keep in zip(full, old) if keep)
            for fixed in range(k+1):
                mass = sum(F(1, n**(j-k)) for y in product(range(n), repeat=k-fixed)
                           if target[:fixed]+y == target)
                mass /= n**(k-fixed)
                assert mass == F(1, n**(j-fixed))
                cases += 1
        assert sum(comb(j, k) for k in range(j+1)) == 2**j
    return cases


def block_avoidance():
    """Exercise the product estimate with intersecting and disjoint supports.

    Each coordinate is a rare bit. Use all subfamilies of five tests,
    fixing at most one bit. Tests meeting a fixed bit are omitted in the
    upper bound, as in CHANGES.
    """
    shapes = [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2)]
    states = tuple(product((0, 1), repeat=4))
    cases = 0
    for denominator in (16, 23):
        weights = [(denominator-1)**(4-sum(w)) for w in states]
        for target in ((1, 1), (0, 1)):
            events = [tuple(k for k, w in enumerate(states)
                            if (w[i], w[j]) == target) for i, j in shapes]
            def mass(indices):
                return F(sum(weights[k] for k in indices), denominator**4)
            p = [mass(e) for e in events]
            for mask in range(1, 1 << len(shapes)):
                indices = [j for j in range(len(shapes)) if (mask >> j) & 1]
                for fixed in [None, *product(range(4), (0, 1))]:
                    remaining = [i for i in indices if fixed is None or fixed[0] not in shapes[i]]
                    eligible = [k for k, w in enumerate(states) if
                                fixed is None or w[fixed[0]] == fixed[1]]
                    avoid = [k for k in eligible if all(k not in events[i] for i in indices)]
                    actual = mass(avoid)/mass(eligible)
                    upper = F(1)
                    for i in remaining:
                        earlier = [j for j in remaining if j < i and set(shapes[i]) & set(shapes[j])]
                        correction = sum(mass(set(events[i]) & set(events[j])) for j in earlier)
                        upper *= 1-p[i]+2*correction
                    assert actual <= upper
                    assert upper <= prod(1-p[i] for i in remaining)*prod(
                        1+4*mass(set(events[i]) & set(events[j]))
                        for i, j in combinations(remaining, 2) if set(shapes[i]) & set(shapes[j]))
                    cases += 1
    return cases


def normalize(point):
    for x in point:
        if x:
            return tuple((x*v) % 3 for v in point)
    raise AssertionError("zero vector")


def projective_arms():
    """PG(3,3) forces the two-arm exception in SLOTS to be relevant."""
    vertices = sorted({normalize(v) for v in product(range(3), repeat=4) if any(v)})
    lines = set()
    for x, y in combinations(vertices, 2):
        plus = normalize(tuple(a+b for a, b in zip(x, y)))
        minus = normalize(tuple(a-b for a, b in zip(x, y)))
        lines.add(frozenset((x, y, plus, minus)))
    assert len(vertices) == 40 and len(lines) == 130
    through = {}
    for line in lines:
        assert len(line) == 4
        for pair in combinations(line, 2):
            key = frozenset(pair)
            assert key not in through
            through[key] = line
    assert len(through) == comb(40, 2)
    root = vertices[0]
    arms = [l - {root} for l in lines if root in l]
    shared = separate = 0
    for first, second in combinations(arms, 2):
        pairs = tuple(product(first, second))
        for ab, cd in combinations(pairs, 2):
            a, b = ab
            c, d = cd
            left = through[frozenset(ab)] - set(ab)
            right = through[frozenset(cd)] - set(cd)
            if a == c or b == d:
                assert not left & right
                separate += 1
            else:
                assert len(left & right) == 1
                shared += 1
    assert shared == separate == 18*comb(13, 2)
    return len(lines), shared, separate


def degree_bucket():
    """Check first-in-bucket domination on every subfamily of a small system."""
    sets = [(0, 1), (1, 2), (0, 3), (2, 4), (0, 2, 3), (3, 4), (1, 4)]
    cases = 0
    for raw in product((0, 1, 4), repeat=len(sets)):
        edges = [(e, z) for e, z in zip(sets, raw) if z]
        first = {}
        while edges:
            degree = [sum(z for e, z in edges if v in e) for v in range(5)]
            v = max(range(5), key=degree.__getitem__)
            base = 1 << (degree[v].bit_length()-1)
            before = first.setdefault(base, degree)
            assert max(before) < 2*base
            assert before[v] >= degree[v] >= base
            edges = [(e, z) for e, z in edges if v not in e]
        cases += 1
    return cases


def main():
    print("Conditional counts", concentrated_projections())
    print("Disjoint certificate arrays", disjoint_certificates())
    print("Conditional split identities", split_masses())
    print("Block avoidance tests", block_avoidance())
    print("Projective lines, shared and separate witness pairs", projective_arms())
    print("Degree bucket configurations", degree_bucket())


if __name__ == "__main__":
    main()
