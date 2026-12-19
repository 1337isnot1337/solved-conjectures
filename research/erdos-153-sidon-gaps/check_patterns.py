"""Small exact arithmetic tests for EXPONENTIAL-PATTERNS.md. Python 3.10+."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from random import Random


def generator(p):
    return next(g for g in range(2, p)
                if len({pow(g, i, p) for i in range(p - 1)}) == p - 1)


def grow(seed, pool, limit):
    """Adjoin integer marks greedily, then recheck all unordered sums."""
    marks = set(seed)
    distances = {abs(a - b) for a, b in combinations(marks, 2)}
    assert 2 * len(distances) == len(marks) * (len(marks) - 1)
    extra = []
    for z in pool:
        if z in marks:
            continue
        gaps = {abs(z - a) for a in marks}
        if len(gaps) == len(marks) and gaps.isdisjoint(distances):
            extra.append(z)
            marks.add(z)
            distances.update(gaps)
            if len(extra) >= limit:
                break
    assert 2 * len({x + y for x in marks for y in marks}) == len(marks) * (len(marks) + 1)
    return extra


def triangle(z, p, c, s):
    """s times the triangular weight."""
    return max(0, s - min((z - c) % p, (c - z) % p))


def discrepancy(points, p, D, mult, c, s, counts):
    assert 0 < 2 * D < p - 1 and 0 < 2 * s <= p
    assert set(mult) == set(range(-D, D + 1)) - {0}
    assert len(set(mult.values()) - {0}) == 2 * D
    m = len(points)
    cols = Counter(x for x, _ in points)
    vertical = set()
    value = 0
    for (x, y), (v, w) in permutations(points, 2):
        if x == v:
            a = (y - w) % p
            assert a and a not in vertical
            vertical.add(a)
        else:
            value += triangle(mult[x - v] * (y - w), p, c, s)
    assert m + len(vertical) == sum(q*q for q in cols.values())
    ordered = m*m - m - len(vertical)
    # Clear the denominators p and s in (4) before squaring.
    error = abs(p * value - s*s * ordered)
    excess = max(0, error - 2 * D * m * p * s)
    assert excess**2 <= 2 * D * p*p * (p*s)**2
    counts["discrepancy"] += 1
    counts["with vertical pairs"] += bool(vertical)
    return value


def columns(p, rng, counts):
    """Test (4) without the full Sidon property or any special multipliers."""
    for D in (1, 3, (p - 3) // 2):
        for _ in range(5):
            cols = defaultdict(set)
            used = set()
            for x in list(range(D + 1)) * 4:
                for y in rng.sample(range(p), p):
                    dy = {(y - z) % p for z in cols[x]} | {(z - y) % p for z in cols[x]}
                    if (0 not in dy and len(dy) == 2 * len(cols[x])
                            and used.isdisjoint(dy)):
                        cols[x].add(y)
                        used.update(dy)
                        break
            points = [(x, y) for x, ys in cols.items() for y in sorted(ys)]
            diff = sorted(set(range(-D, D + 1)) - {0})
            mult = dict(zip(diff, rng.sample(range(1, p), 2 * D)))
            for c, s in product((0, p // 2, p - 1), (1, p // 5, p // 2)):
                discrepancy(points, p, D, mult, c, s, counts)


def patterns(p, rng, counts):
    g = generator(p)
    for u, R, trim in product((1, p - 1), (2*p, 3*p + 1), (0, p // 5)):
        J = range(1 + trim, p - trim)
        c, s = J[len(J)//2], len(J)//8
        D = p // 3
        mult = {d: pow(1 - pow(g, -d, p), -1, p)
                for d in range(-D, D + 1) if d}
        logs = {u * pow(g, j, p) % p: j for j in range(p - 1)}
        B = {logs[z] * R + z for z in J}
        assert len(B) == len(J)
        for r in (0, 1, p // 4):
            retained = B - set(rng.sample(sorted(B), r))
            # The extras all lie well outside the pattern. All vertical
            # ordinates are in a single short interval, even before reduction.
            offset = rng.choice((-2*p, 2*p))
            shift = rng.randrange(R - s + 1)
            pool = [R * (offset + x) + shift + y
                    for x in range(D + 1) for y in range(s)]
            rng.shuffle(pool)
            extra = grow(retained, pool, p)
            H = [divmod(a, R) for a in extra]
            value = discrepancy(H, p, D, mult, c, s, counts)
            assert value <= s * (D * (D+1) + 4*D*r)
            contributions = defaultdict(set)
            for (x, y), (v, b) in permutations(H, 2):
                if x == v:
                    continue
                d, w = x - v, y - b
                z = mult[d] * w % p
                if not triangle(z, p, c, s):
                    continue
                assert z in J and z - w in J
                j = logs[z]
                assert logs[z-w] == (j-d) % (p-1)
                assert j not in contributions[d]
                contributions[d].add(j)
                if 0 <= j - d < p - 1:
                    assert R*j + z not in retained or R*(j-d) + z-w not in retained
                    counts["deletion"] += 1
                else:
                    counts["exponent wrap"] += 1
            for d, starts in contributions.items():
                assert len(starts) <= abs(d) + 2*r
            counts["patterns"] += 1


def cyclic(M, seed, rng, counts):
    """Check the two-end triangular cover and every extra difference."""
    for cut in range(M):
        B = {(x + cut) % M for x in seed}
        k = len(B)
        reps = {(x - y) % M: (x, y) for x, y in permutations(sorted(B), 2)}
        assert len(reps) == k * (k - 1) and 0 not in reps
        missing = M - 1 - len(reps)
        for s in range(1, M // 2 + 1):
            n = len(B.intersection(range(s)))
            weighted = sum(triangle(z, M, 0, s) + triangle(z, M, s - 1, s)
                           for z in B)
            assert s*n <= weighted
            assert max(0, M*weighted - 2*k*s*s)**2 <= 4*(s*M)**2*(k-1+missing)
            counts["cyclic intervals"] += 1
        L = M // 4
        pool = list(range(2*M, 2*M + L + 1))
        rng.shuffle(pool)
        extra = grow(B, pool, M)
        differences = {abs(x-y) for x, y in combinations(extra, 2)}
        left = {x for x in B if x < L}
        right = {x for x in B if x >= M - L}
        assert len(differences) <= missing + len(left) * len(right)
        for d in differences:
            if d in reps:
                x, y = reps[d]
                assert x - y == d - M and x in left and y in right
                counts["cyclic wrap"] += 1
            else:
                counts["missing residue"] += 1
        counts["cyclic cuts"] += 1


def main():
    rng = Random(153)
    counts = Counter()
    for p in (17, 29, 43, 53, 97):
        columns(p, rng, counts)
        patterns(p, rng, counts)
    for M, seed in ((7, [0, 1, 3]), (13, [0, 1, 3, 9]), (21, [0, 1, 4, 14, 16])):
        cyclic(M, seed, rng, counts)
        cyclic(M, seed[1:], rng, counts)
    for p in (5, 7, 11, 13):
        g = generator(p)
        M = p * (p-1)
        seed = [a for a in range(M) if a % p == pow(g, a, p)]
        assert len(seed) == p - 1
        cyclic(M, seed, rng, counts)
    assert all(counts[key] > 0 for key in ("exponent wrap", "deletion",
                                            "cyclic wrap", "missing residue"))
    print(dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
