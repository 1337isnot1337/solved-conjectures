"""Independent graph checks for the marked circle and two exchanges."""

from collections import Counter
from itertools import combinations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

V = range(34)
ROWS = range(11)
LAYERS = range(3)
PARAMS = list(product(ROWS, ROWS, LAYERS))
ACTIONS = list(product(range(1, 11), ROWS, LAYERS))
CENTRE = "bchdifghijdabcfefaeijkabcdejghkgkl"
MOVES = [None, (4, 26), (8, 30), (10, 32), (13, 19)]
ANCHORS = {0, 1, 5, 6, 7, 9}
NEXT = (1, 2, 7, 5, 8, 9, 0, 4, 10, 6, 3)


def crt(i, z):
    return (i + 22 * (z - i)) % 33


def split(a, b, z):
    u, v = crt(a, z), crt(b, z)
    mate = [33 if x == u else (2 * (u if x % 3 == z else v) - x) % 33
            for x in range(33)] + [u]
    assert all(mate[x] != x and mate[mate[x]] == x for x in V)
    return mate


def success(block, mate):
    # Union and find on the eleven triples and the singleton.
    parent = list(range(12))

    def find(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for v, w in enumerate(mate):
        if v < w:
            parent[find(block[v])] = find(block[w])
    return len({find(x) for x in range(12)}) == 1


def key(block):
    return frozenset(frozenset(v for v in V if block[v] == i) for i in range(12))


def swap(block, x, y):
    out = block.copy()
    assert x != 33 and y != 33 and block[x] != block[y]
    out[x], out[y] = block[y], block[x]
    return out


def cases():
    start = [ord(x) - ord('a') for x in CENTRE]
    assert sorted(start) == [x // 3 for x in V]
    for move in MOVES:
        yield start if move is None else swap(start, *move)


def route(outcomes, i, j):
    # Use a spare point of the second block if one endpoint is the centre.
    start = outcomes[0]
    x, y = MOVES[j]
    if i == 0:
        alt = next(z for z in V if z != y and start[z] == start[y])
        first = (x, alt)
        middle = swap(start, *first)
    else:
        first = MOVES[i]
        middle = start
    second = (alt, y) if i == 0 else (x, y)
    assert swap(middle, *first) == outcomes[i]
    assert swap(middle, *second) == outcomes[j]
    assert ANCHORS.isdisjoint(middle[x] for x in first + second)
    return middle, first, second


def relabel(block, g):
    r, b, c = g
    out = [None] * 33 + [11]
    for x in range(33):
        out[crt(r * x + b, x + c)] = block[x]
    assert sorted(out) == sorted(block)
    return out


def check_circle():
    outcomes = list(cases())
    assert len({key(L) for L in outcomes}) == 5
    for i, j in combinations(range(5), 2):
        route(outcomes, i, j)
    for L in outcomes[:4]:
        for i in ROWS:
            assert sorted(L[i:33:11]) == sorted([i, i, NEXT[i]])
    for h in ROWS:
        edge = [(i, (2*h-i) % 11) for i in ROWS]
        graph = edge + [(NEXT[i], NEXT[j]) for i, j in edge]
        seen = {h}
        for _ in ROWS:
            seen |= {j for i, j in graph if i in seen}
        assert len(seen) == 11
    failures = [{p for p in PARAMS if not success(L, split(*p))} for L in outcomes]
    failures[4] = {(a, b, z) for a, b, z in failures[4] if a != b}
    assert list(map(len, failures)) == [8, 6, 7, 9, 3]
    assert failures[1] == {(0, 6, 0), (9, 0, 0), (1, 7, 0),
                           (6, 1, 2), (7, 5, 2), (10, 0, 2)}
    assert failures[4] == {(9, 6, 0), (9, 6, 2), (3, 9, 1)}
    for a, b, z in PARAMS:
        if a != b:
            orbit = {((r*a+t) % 11, (r*b+t) % 11, (z+s) % 3)
                     for r, t, s in ACTIONS}
            assert len(orbit) == 330
    assert len({key(relabel(outcomes[1], g)) for g in ACTIONS}) == 330
    assert 330 - 33 * 6 == 132
    assert 32 * 30 < 3 * 330 and 33 * 33 < 4 * 330
    print("Split misses on the five outcomes", list(map(len, failures)))
    return outcomes


def hybrid():
    # The colour order is the lexicographic order on (row, layer).
    M = []
    for a, z in product(ROWS, LAYERS):
        b = (a+1) % 11 if z == 2 else (a % 10 + 1 if a else 0)
        M.append(split(a, b, z))
    for x in range(33):
        if x % 11 in (1, 10):
            M[0][x], M[1][x] = M[1][x], M[0][x]
    return M


def closure(colour, mates, seed):
    # Any complete subgraph filled by its own colours must be closed
    # under applying the colour of an internal edge to an internal point.
    S = set(seed)
    while len(S) <= 12:
        cols = {colour[x, y] for x, y in combinations(S, 2)}
        T = {mates[c][v] for c, v in product(cols, S)}
        if T <= S:
            break
        S |= T
    return S


def proper(M):
    assert len(M) == 33
    assert all(all(m[m[x]] == x and m[x] != x for x in V) for m in M)
    assert all(len({m[x] for m in M}) == 33 for x in V)
    return {(x, y): c for c, m in enumerate(M) for x, y in enumerate(m)}


def fixed_points(M, root, a, b, k):
    def partner(c, x):
        y = M[c][x]
        return x if y == root else y

    def power(x):
        for _ in range(k):
            x = partner(a, partner(b, x))
        return x

    return sum(x != root and power(x) == x for x in V)


def force(outcomes, g, i, j, colour, M):
    P, s, t = route(outcomes, i, j)
    r, b, c = g

    def image(x):
        return crt(r*x+b, x+c)

    Q = relabel(P, g)
    endpoints = {image(x) for x in s+t}
    moves = 0
    for row in ANCHORS:
        x, y = [image(u) for u in V if u != 33 and u % 11 == row and P[u] == row]
        z, = [v for v in V if Q[v] == row and v not in (x, y)]
        d = colour[x, y]
        w = M[d][33]
        assert Q[w] != row
        if w in endpoints:
            continue
        assert z not in endpoints
        bad = swap(Q, z, w)
        assert not success(bad, M[d])
        for a, h in (s, t):
            assert {Q[z], Q[w]} != {Q[image(a)], Q[image(h)]}
            final = swap(swap(bad, z, w), image(a), image(h))
            assert all(success(final, m) for m in M)
        moves += 1
    assert moves >= 2


def check_hybrid(outcomes):
    M = hybrid()
    colour = proper(M)
    old = proper([split(i, i, j) for i, j in product(ROWS, LAYERS)])
    assert all(len({old[x, m[x]] for x in V}) == 2 for m in M)
    assert all(all(m[x] % 11 == (-x) % 11 for x in range(33) if x % 11)
               for m in M[:2])
    small = set()
    for seed in combinations(V, 3):
        S = closure(colour, M, seed)
        if len(S) <= 12:
            small.add(frozenset(S))
    assert small == {frozenset(range(2, 33, 3)) | {33}}
    witnesses = [(0, 5, 7), (0, 1, 2), (0, 5, 4)]
    for root in V:
        assert any(3 <= fixed_points(M, root, *u) < 33 for u in witnesses)
    print("Only one closure of size at most twelve", sorted(next(iter(small))))
    hist = Counter()
    base = 0
    for g in ACTIONS:
        wins = [all(success(relabelled, m) for m in M)
                for relabelled in (relabel(L, g) for L in outcomes)]
        base += wins[1]
        hist[sum(wins[:4])] += 1
        if sum(wins[:4]) == 4:
            for i, j in combinations(range(4), 2):
                force(outcomes, g, i, j, colour, M)
    assert base == 201 and max(hist) == 4
    print("Hybrid, reference wins", base, "and wins per parameter", sorted(hist.items()))


def cyclic_count():
    # Fixed vertex labels, colour names ignored. The state records
    # the numbers still free for permutations within the three layers.
    tab = Counter({(0, 0, 0): 1})
    for _ in ROWS:
        nxt = Counter()
        for state, count in tab.items():
            for available in product((0, 1), repeat=3):
                ways = (62, 31, 0, 1)[sum(available)]
                nxt[tuple(x+y for x, y in zip(state, available))] += count * ways
        tab = nxt
    n = sum(count * factorial(a) * factorial(b) * factorial(c)
            for (a, b, c), count in tab.items())
    assert n == 1582182306074834791774863104
    print("Two old cyclic colours per new matching", n)


if __name__ == "__main__":
    check_hybrid(check_circle())
    cyclic_count()
