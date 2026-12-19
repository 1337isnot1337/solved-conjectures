"""Finite part of the A3 obstruction. Run with Python 3.10+ without -O."""
from collections import defaultdict
from functools import cache
from itertools import combinations, permutations, product

D = ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 4),
     (1, 5), (3, 5), (2, 6), (4, 6), (5, 6))
S = tuple(range(7))
G = D + tuple((a + 7, b + 7) for a, b in D) + ((0, 7),)


def graph(edges, n):
    rows = [0] * n
    for a, b in edges:
        rows[a] |= 1 << b
        rows[b] |= 1 << a
    return rows


def legal(rows):
    return all((rows[i] & rows[j]).bit_count() + ((rows[i] >> j) & 1) <= 2
               for i, j in combinations(range(len(rows)), 2))


def moved(edges, p):
    return tuple(sorted((min(p[i], p[j]), max(p[i], p[j])) for i, j in edges))


copies = {moved(D, p): p[0] for p in permutations(S)}
assert len(copies) == 1260


@cache
def autos(a, k):
    return [p + q for p in permutations(S[:k]) for q in permutations(S[k:])
            if moved(a, p + q) == a]


@cache
def least(a, indices):
    return all(a <= moved(a, S[:indices[0]] + p + S[indices[-1]+1:])
               for p in permutations(indices)) if indices else True


def pairs(k):
    # Signed blocks i,j have the same sign order. The two sides of the
    # difference are i+ with j-, and j+ with i-. Sort each sign separately.
    choices = [(d, m) for d, m in copies.items()
               if least(tuple(e for e in d if e[1] < k), S[:k])
               and least(tuple(e for e in d if e[0] >= k), S[k:])]
    links = defaultdict(set)
    p = tuple(t if t < k else 7+t for t in S)
    q = tuple(7+t if t < k else t for t in S)
    for (x, h), (y, l) in product(choices, repeat=2):
        edges = moved(x, p) + moved(y, q) + (tuple(sorted((p[h], q[l]))),)
        a = tuple(sorted((i, j) for i, j in edges if j < 7))
        b = tuple(sorted((i-7, j-7) for i, j in edges if i >= 7))
        links[a, b].add(tuple(sorted((i, j-7) for i, j in edges if i < 7 <= j)))
    return links


def reps(links, k, a, b, fix_first):
    seen = set()
    for x in sorted(links[a, b]):
        if x not in seen:
            for p in ([S] if fix_first else autos(a, k)):
                for q in autos(b, k):
                    seen.add(tuple(sorted((p[u], q[v]) for u, v in x)))
            yield x


def between(x, i, j):
    return tuple((7*i+u, 7*j+v) for u, v in x)


def triples(k, links):
    # Order the three blocks. Fix one link up to both internal groups,
    # then a second link up to the third group. Keep every last link.
    follow = defaultdict(set)
    for a, b in links:
        if a <= b:
            follow[a].add(b)
    for a, b in links:
        if a > b:
            continue
        for c in follow[a] & follow[b]:
            base = a + between(b, 1, 1) + between(c, 2, 2)
            for x, z, y in product(reps(links, k, a, b, False),
                                   reps(links, k, a, c, True), links[b, c]):
                rows = graph(base + between(x, 0, 1) + between(z, 0, 2)
                             + between(y, 1, 2), 21)
                if legal(rows):
                    yield rows


def lookup(rows, vertices):
    # All four identifications with a single labelled copy of D.
    edges = tuple((i, j) for i, j in combinations(S, 2)
                  if (rows[vertices[i]] >> vertices[j]) & 1)
    assert edges in copies
    for p in labellings[edges]:
        yield tuple(vertices[j] for j in p)


labellings = defaultdict(list)
for perm in permutations(S):
    labellings[moved(D, perm)].append(perm)


def anchored(k, rows):
    # The anchor is the first block minus the second, in fixed G order.
    # The second root is first minus third. Keep its common sites and all
    # seven outside signs, contact masks and outside adjacency masks.
    for i, j, h in permutations(range(3)):
        P = tuple(7*i+t if t < k else 7*j+t for t in S)
        N = tuple(7*j+t if t < k else 7*i+t for t in S)
        for p, q in product(lookup(rows, P), lookup(rows, N)):
            U = p + q
            y = sum(1 << r for r, v in enumerate(U) if v // 7 == i)
            cols = tuple((-1 if t < k else 1,
                          sum(1 << r for r, v in enumerate(U) if rows[7*h+t] >> v & 1),
                          (rows[7*h+t] >> (7*h)) & 127) for t in S)
            order = sorted(S, key=lambda t: cols[t][:2])
            yield y, tuple((cols[t][0], cols[t][1],
                            sum(1 << j for j, s in enumerate(order) if cols[t][2] >> s & 1))
                           for t in order)


def compatible(a, b, reverse):
    # Reverse replaces the second added root by anchor minus that root.
    Y, R = a
    Z, T = b
    if reverse:
        Z ^= 16383
    d = 7 - (Y & Z).bit_count()
    choices = [(u, v) for u in S for v in S
               if R[u][1] == T[v][1] and (R[u][0] != T[v][0]) == reverse]
    if len(choices) < d:
        return False
    for pairs in combinations(choices, d):
        if len({u for u, v in pairs}) < d or len({v for u, v in pairs}) < d:
            continue
        if any(((R[i][2] >> j) ^ (T[x][2] >> y)) & 1
               for (i, x), (j, y) in combinations(pairs, 2)):
            continue
        where = {v: 14+u for u, v in pairs}
        for v in S:
            if v not in where:
                where[v] = 21 + len(where) - d
        rows = graph(G, 28-d)
        for ext, index in ((R, range(14, 21)), (T, where)):
            for u, (_, contact, inside) in enumerate(ext):
                w = index[u]
                rows[w] |= contact
                for j in range(14):
                    if contact >> j & 1:
                        rows[j] |= 1 << w
                for v in S:
                    if inside >> v & 1:
                        rows[w] |= 1 << index[v]
        if legal(rows):
            return True
    return False


def check(k):
    links = pairs(k)
    anchors = set()
    count = 0
    for rows in triples(k, links):
        count += 1
        if k == 4:
            for i in range(3):
                for t in S:
                    a = (rows[7*i+t] >> (7*i)) & 127
                    assert a.bit_count() == 2 and (a < 16 if t < 4 else a % 16 == 0)
        anchors.update(anchored(k, rows))
    print('k, links, triples, anchors', k, sum(map(len, links.values())),
          count, len(anchors), flush=True)
    hits = set()
    for x, y in product(anchors, repeat=2):
        for reverse in (False, True):
            z = y[0] ^ (16383 if reverse else 0)
            overlap = (x[0] & z).bit_count()
            if overlap not in hits and compatible(x, y, reverse):
                hits.add(overlap)
    print('surviving overlaps', hits, flush=True)
    assert hits == ({7} if k == 4 else set())


if __name__ == '__main__':
    for size in (7, 6, 5, 4):
        check(size)
