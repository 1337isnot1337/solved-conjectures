"""Exact finite checks for the half-integral construction. Python 3.10+."""
from itertools import combinations, permutations, product
from math import gcd

H = tuple(range(5))
PAIRS = list(combinations(H, 2))
TYPES = PAIRS[1:]  # 0 and 1 are the apices


def unit(i, j):
    return tuple(int({i, j} == set(e)) for e in PAIRS)


def diff(a, b, c, d):
    return tuple(w + x - y - z for w, x, y, z in zip(a, b, c, d))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


SWITCHES = [diff(unit(a,c), unit(b,d), unit(a,d), unit(b,c))
            for (a,b), (c,d) in combinations(TYPES, 2) if len({a,b,c,d}) == 4]
assert len(SWITCHES) == 12


def initial_rays():
    for size in (1, 2):
        for side in combinations(H, size):
            yield tuple(int((a in side) != (b in side)) for a, b in PAIRS)
    for side in PAIRS:
        yield tuple(1 + int((a in side) == (b in side)) for a, b in PAIRS)


def metric_rays():
    zero = (0,) * 10
    planes = [diff(unit(i,k), unit(k,j), unit(i,j), zero)
              for i,j in PAIRS for k in H if k not in (i,j)]
    cones = {frozenset(initial_rays())}
    for h in SWITCHES:
        rays = set().union(*cones)
        val = {x: dot(h, x) for x in rays}
        active = {x: sum(1 << i for i, a in enumerate(planes) if dot(a, x) == 0)
                  for x in rays}
        new = set()
        for cone in cones:
            pos = {x for x in cone if val[x] > 0}
            neg = {x for x in cone if val[x] < 0}
            if not pos or not neg:
                new.add(cone)
                continue
            middle = set(cone) - pos - neg
            for x, y in product(pos, neg):
                common = active[x] & active[y]
                # A third ray in their common face rules out adjacency.
                if any(z not in (x, y) and active[z] & common == common for z in cone):
                    continue
                r = [val[x]*b - val[y]*a for a, b in zip(x, y)]
                divisor = gcd(*r)
                middle.add(tuple(i // divisor for i in r))
            new.update((frozenset(pos | middle), frozenset(neg | middle)))
        planes.append(h)
        cones = new
    rays = set().union(*cones)
    assert (len(cones), len(rays)) == (426, 100)
    return rays


# One representative per orbit. Entries in PAIRS order, then TYPES order.
CERTIFICATES = """
0001001011 001001011
0011011110 100100001
0111111000 000000111
0112112211 110110211
1000111000 000111000
1001110011 110001100
1012121121 210121101
1111112211 111111111
1112121111 111111111
1112221011 112001211
1112221211 110221211
1122213312 211122221
1123232121 101212123
2011211112 211011112
2111111222 111111222
2112112211 112112011
2113131222 131113222
2123321121 232012212
"""


def prices():
    certified = set()
    for line in CERTIFICATES.strip().splitlines():
        z, p = [tuple(map(int, s)) for s in line.split()]
        assert len(z) == 10 and len(p) == 9
        d = lambda a, b: dot(z, unit(a,b))
        for i, (a,b) in enumerate(TYPES):
            for j, (c,e) in enumerate(TYPES):
                assert p[i]+p[j] >= min(d(a,c)+d(b,e), d(a,e)+d(b,c))
        # Worst relative weight in the interval [17/20,23/20].
        s = [z[i+1]-p[i] for i in range(9)]
        coeff = [2*(s[i]+s[i+3]) for i in range(3)] + s[6:]
        assert sum(min(17*a, 23*a) for a in coeff) >= 0
        for apices, triangle in product(permutations(H[:2]), permutations(H[2:])):
            v = apices + triangle
            certified.add(tuple(d(v[a], v[b]) for a, b in PAIRS))
    assert certified == metric_rays()
    print("Metric cones, rays, price representatives:", 426, len(certified), 18)


def minors():
    # Laplace expansion along the last column. Store nonzero minors only.
    old = {(): {0: 1}}
    checked = 0
    for k in range(1, 6):
        table = {}
        for cols in combinations(range(12), k):
            row = {}
            for mask, det in old[cols[:-1]].items():
                for i, x in enumerate(SWITCHES[cols[-1]]):
                    if x == 0 or mask >> i & 1:
                        continue
                    sign = (-1)**((mask >> i).bit_count())
                    new = mask | (1 << i)
                    row[new] = row.get(new, 0) + sign*det*x
            assert all(abs(v) <= (2 if k in (3, 4) else 1) for v in row.values())
            table[cols] = {m: v for m, v in row.items() if v}
            if k in (3, 4):
                even = sum(1 << i for i in range(10)
                           if sum(SWITCHES[j][i] for j in cols) % 2 == 0)
                if any(m & even == m for m in table[cols]):
                    yield cols
            checked += len(table[cols])
        old = table
    print("Nonzero minors of orders 1 to 5:", checked)


COVERS = [set(s) for s in combinations(range(10), 3)
          if len({v for i in s for v in PAIRS[i]}) == 5]


def rounding():
    candidates = excluded = patterns = 0
    for cols in minors():
        candidates += 1
        rows = list(zip(*(SWITCHES[j] for j in cols)))
        odd = [i for i, row in enumerate(rows) if sum(row) % 2]
        even = [i for i, row in enumerate(rows) if any(row) and sum(row) % 2 == 0]
        moves = []
        for sign in product((-1, 1), repeat=len(cols)):
            y = [dot(sign, row) for row in rows]
            if max(map(abs, y)) <= 2:
                moves.append(y)
        # +1 at zero, -1 at the upper bound, 0 at an interior integer.
        for pattern in product((-1, 0, 1), repeat=len(even)):
            if pattern.count(-1) > 2:
                continue  # odd entries use positive mass, total is 3L
            patterns += 1
            if any(all(y[i]*t >= 0 for i, t in zip(even, pattern)) for y in moves):
                continue
            excluded += 1
            # The normalized E is a mixture of three-edge covers.
            allowed = [s for s in COVERS if all(t == 0 or (i in s) == (t == -1)
                                                for i, t in zip(even, pattern))]
            assert not allowed or any(len({i in s for s in allowed}) < 2 for i in odd)
    print("Fractional column sets, patterns, excluded patterns:", candidates, patterns, excluded)


if __name__ == "__main__":
    assert __debug__ and len(COVERS) == 30
    prices()
    rounding()
