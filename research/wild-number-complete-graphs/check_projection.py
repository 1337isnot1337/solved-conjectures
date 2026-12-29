"""Three distinct exceptional homes at order 21. Python 3.10+, no dependencies.

Profiles count AA, BB, CC, AB, AC, BC pairs and A, B, C singletons.
Signatures list the partners' teams for the three exceptional colours.
Only ordinary points are used for seeds. Team and colour names are 0, 1, 2.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod

NAMES = range(3)
PAIRS = tuple((i, i) for i in NAMES) + tuple(combinations(NAMES, 2))
WEIGHTS = PAIRS + tuple((i,) for i in NAMES)
CELLS = range(6)
UNIT = 152  # 3600 * 19/450
MARGIN = 224
GOAL = 1008


def profiles(home):
    for aa in product(range(4), repeat=3):
        stubs = [7 - (i == home) - 2 * aa[i] for i in NAMES]
        cross = tuple(10 - sum(aa) - stubs[3-i-j] for i, j in PAIRS[3:])
        if min(cross) >= 0:
            yield aa + cross + tuple(int(i == home) for i in NAMES)


def relabel(L, order):
    ids = [WEIGHTS.index(tuple(sorted(order[i] for i in pair))) for pair in WEIGHTS]
    return tuple(tuple(L[j][i] for i in ids) for j in order)


def cases():
    for L in product(*(profiles(i) for i in NAMES)):
        if tuple(map(sum, zip(*L))) != (3, 3, 3, 7, 7, 7, 1, 1, 1):
            continue
        if L == min(relabel(L, o) for o in permutations(NAMES)):
            yield L


def candidates(L, i):
    """Support and guaranteed counts from just one specified incidence."""
    def count(j, t):
        index = PAIRS.index(tuple(sorted((i, t))))
        return (1 + (i == t)) * L[j][index]

    possible = tuple(p for p in permutations(NAMES) if all(count(j, p[j]) for j in NAMES))
    choices = {}
    for j, t in product(NAMES, repeat=2):
        n = count(j, t) - (i != j and i != t)
        if n > 0:
            event = tuple(p for p in possible if p[j] == t)
            assert event
            choices[event] = max(n, choices.get(event, 0))
    return possible, choices


def attempts(L):
    teams = tuple(candidates(L, i) for i in NAMES)
    for k in NAMES:
        i, j = (k+1) % 3, (k+2) % 3
        for (U, a), (V, b) in product(teams[i][1].items(), teams[j][1].items()):
            if a == b == 1 and any(x.index(j) == y.index(i) for x in U for y in V):
                continue
            family = []
            for x, y, z in product(U, V, teams[k][0]):
                D = tuple((z, x, y)[(h-k) % 3] for h in NAMES)
                T = residual(L, D)
                if min(map(min, T)) >= 0:
                    family.append((T, D))
            assert family
            yield family


def residual(L, D):
    """Assume all three seed edges have regular colours."""
    out = []
    for p, col in zip(L, zip(*D)):
        v = list(p)
        for i, j in enumerate(col):
            v[PAIRS.index(tuple(sorted((i, j))))] -= 1
        out.append(tuple(v))
    return tuple(out)


@cache
def polynomial(p):
    d = Counter({(0, 0, 0): 1})
    for term, n in zip(WEIGHTS, p):
        for _ in range(n):
            old = d.copy()
            for u, m in old.items():
                d[tuple(u[i] + term.count(i) for i in NAMES)] += m
    return d


def sizes(x, y, z, flip):
    b, c = 2*y+z, 2*z+x
    return (2*x+y, c, b) if flip else (2*x+y, b, c)


@cache
def price(p, flip):
    """First moment in counts out of 729000 completions."""
    out = 0
    for x, y, z in product(NAMES, repeat=3):
        if x+y+z:
            u = sizes(x, y, z, flip)
            count = 2**((x == 1)+(y == 1)+(z == 1)) * polynomial(p)[u]
            q, r = divmod(729000 * count, prod(comb(6, t) for t in u))
            assert r == 0
            out += q
    return out


def matchings(U):
    if not U:
        yield ()
        return
    a = U[0]
    for b in U[1:]:
        for tail in matchings(tuple(i for i in U if i not in (a, b))):
            yield ((a, b),) + tail


LAYOUTS = tuple((singles, u, v) for singles in combinations(CELLS, 2)
                for u, v in matchings(tuple(i for i in CELLS if i not in singles)))
assert len(LAYOUTS) == 45 and MARGIN * 16200 == GOAL * 3600

# Within A use labels 0,1,2 for complete pairs. The other possibilities
# are a cross pair, a singleton, or a point paired to a seed vertex.
TO_B, TO_C, FREE, EXPOSED = 3, 4, 5, 6


@cache
def partial(p, flip, chosen, x):
    """Sum over z. The A points of the closed side have been specified."""
    if EXPOSED in chosen or any(chosen.count(i) == 1 for i in NAMES):
        return 0
    y = len(chosen) - 2*x
    bbcc = polynomial((0, p[1], p[2], 0, 0, p[5], 0, p[7], p[8]))
    result = 0
    for z in NAMES:
        if x+y+z:
            _, b, c = sizes(x, y, z, flip)
            n = bbcc[0, b-chosen.count(TO_B), c-chosen.count(TO_C)]
            weight, rem = divmod(3600, comb(6, b) * comb(6, c))
            assert rem == 0
            result += n * comb(2, z) * weight
    return result


@cache
def value(p, flip, s, u, v):
    return sum(partial(p, flip, tuple(sorted(a+b)), x)
               for a in ((), s[:1], s[1:], s)
               for x, b in ((0, ()), (1, u), (1, v), (2, u+v)))


@cache
def vector(p, flip, roles):
    result = tuple(value(p, flip, *(tuple(roles[i] for i in part) for part in row))
                   for row in LAYOUTS)
    assert 16200 * sum(result) == 3600 * price(p, flip)
    return result


def nonhome_check():
    """A regular colour of B or C has constant conditional cost."""
    for home in (1, 2):
        for u, v in ((0, 0), (1, 0), (0, 1)):
            p = [0] * 9
            p[home], p[6+home] = 2+u, 1-u
            p[PAIRS.index((0, 3-home))] = 5+v
            tag = TO_C if home == 1 else TO_B
            for i in CELLS:
                roles = tuple(EXPOSED if j == i and not v else tag for j in CELLS)
                for flip in (False, True):
                    assert set(vector(tuple(p), flip, roles)) == {(1-u+v) * UNIT}


def split(U):
    """One of the ten unordered splits of six into triples."""
    if 0 not in U:
        U = set(CELLS) - set(U)
    return tuple(sorted(U))


SPLITS = tuple((0,) + t for t in combinations(range(1, 6), 2))
EDGES = tuple((SPLITS.index(split(Y + (X[0],))),
               SPLITS.index(split(Z + (X[0],)))) for X, Y, Z in LAYOUTS)
assert all(i != j for i, j in EDGES) and len({tuple(sorted(e)) for e in EDGES}) == 45


def home_check():
    """Verify all 90 active placements in the split formula, in both orientations."""
    for (X, P, Q), pair in zip(LAYOUTS, EDGES):
        for d, e in permutations(X):
            roles = tuple(FREE if i == d else EXPOSED if i == e else int(i in Q)
                          for i in CELLS)
            for v in (0, 1):
                p = (2, 0, 0, 0, 0, 5+v, 1, 0, 0)
                expected = tuple(80*(1+2*v)*(d in S) + 80*(2+v)*(e in S)
                                 + 180*(1+v)*sum(i in pair for i in edge)
                                 for (S, _, _), edge in zip(LAYOUTS, EDGES))
                for flip in (False, True):
                    assert vector(p, flip, roles) == expected


@cache
def placements(counts, contacts):
    """All simultaneous exceptional roles on the first team."""
    i, j = (c for c in NAMES for _ in range(counts[c][0]))
    # The point at 4 is missed by exception 0. Point 5 faces the seed within A.
    home = (i, i, j, j, 0, contacts[0])
    tag = (0, 0, int(i == j), int(i == j), FREE, EXPOSED)
    out = set()
    for to_b in product(*(tuple(c for c in NAMES if c != h) for h in home)):
        to_c = tuple(3-b-h for b, h in zip(to_b, home))
        if any(to_b.count(c) != counts[c][1] + (c == contacts[1])
               or to_c.count(c) != counts[c][2] + (c == contacts[2]) for c in NAMES):
            continue
        for x in CELLS:
            if to_b[x] != contacts[1]:
                continue
            for y in CELLS:
                if to_c[y] != contacts[2]:
                    continue
                def role(k, c):
                    if c == home[k]:
                        return tag[k]
                    if c == to_b[k]:
                        return EXPOSED if k == x else TO_B
                    return EXPOSED if k == y else TO_C

                rows = [tuple(role(k, c) for c in NAMES) for k in CELLS]
                # Relabel the two complete pairs and their endpoints together.
                P, Q = sorted((sorted(rows[:2]), sorted(rows[2:4])))
                out.add(tuple(zip(*(P + Q + rows[4:]))))
    return out


@cache
def condition(T, D, k):
    """Cycle the chosen team and its home colour into first position."""
    order = tuple((i+k) % 3 for i in NAMES)
    profiles = relabel(T, order)
    counts = tuple((p[0], p[3], p[4]) for p in profiles)
    contacts = tuple((D[i].index(k) - k) % 3 for i in order)
    return profiles, placements(counts, contacts)


@cache
def works(T, roles):
    """Seek one subgraph certificate valid for all regular matchings."""
    costs = [tuple(map(sum, zip(*(vector(p, f, r) for p, r in zip(T, roles)))))
             for f in (False, True)]
    values = [(3600 - 12*UNIT - min(a, b) - 80*(6 - (4 in X) - 2*(5 in X)))
              for (X, _, _), a, b in zip(LAYOUTS, *costs)]
    order = sorted((j for j in range(45) if values[j] > 0), key=lambda j: -values[j])
    # Only success is used. Skipping up to two early edges can admit more later.
    for skip in ((), *combinations(range(10), 1), *combinations(range(10), 2)):
        for k in range(1, 10):
            for h in range(1, 16):
                degrees = [0]*10
                singles = [0]*6
                total = 0
                for index, e in enumerate(order):
                    a, b = EDGES[e]
                    x, y = LAYOUTS[e][0]
                    if index in skip or max(degrees[a], degrees[b]) >= k:
                        continue
                    if max(singles[x], singles[y]) >= h:
                        continue
                    degrees[a] += 1
                    degrees[b] += 1
                    singles[x] += 1
                    singles[y] += 1
                    total += values[e]
                if total >= 2160*k + 240*h + MARGIN:
                    return True
    return False


@cache
def direct(T):
    regular = 18 * 30780
    return regular + min(sum(price(p, f) for p in T) for f in (False, True)) + GOAL <= 729000


@cache
def check(T, D):
    if direct(T):
        return 0
    for k in sorted(NAMES, key=lambda k: len(condition(T, D, k)[1])):
        t, options = condition(T, D, k)
        assert options
        if all(works(t, r) for r in options):
            return len(options)
    return None


def prove(L):
    def key(family):
        terms = [min(len(condition(t, d, k)[1]) for k in NAMES)
                 for t, d in family if not direct(t)]
        return sum(terms), len(family)

    for family in sorted(attempts(L), key=key):
        costs = []
        for t, d in family:
            n = check(t, d)
            if n is None:
                break
            costs.append(n)
        else:
            return costs
    raise AssertionError(L)


if __name__ == '__main__':
    nonhome_check()
    home_check()
    certified = [prove(L) for L in cases()]
    counts = [n for result in certified for n in result]
    assert len(certified) == 99
    print('Initial profile matrices', len(certified))
    print('Direct cases', counts.count(0))
    print('Conditional cases', len(counts) - counts.count(0))
    print('Local role assignments checked for these cases', sum(counts))
    print('Guaranteed winning partitions', GOAL)
