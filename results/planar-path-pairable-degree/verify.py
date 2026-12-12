#!/usr/bin/env python3
"""Exact finite checks for both planar degree bounds. Only the standard library."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product


HUBS = range(4)
EDGES = list(combinations(HUBS, 2))
INDEX = {e: i for i, e in enumerate(EDGES)}


def edge(a, b):
    return (a, b) if a < b else (b, a)


def steps(path):
    return [edge(a, b) for a, b in zip(path, path[1:])]


def routes(a, b):
    rest = set(HUBS) - {a, b}
    for length in range(3):
        for middle in permutations(rest, length):
            yield (a, *middle, b)


ROUTES = [list(routes(*e)) for e in EDGES]


@cache
def pack(supply, demand):
    """Direct integral path search, with no use of the cut criterion."""
    if not any(demand):
        return ()
    i = demand.index(max(demand))
    left = list(demand)
    left[i] -= 1
    for path in ROUTES[i]:
        available = list(supply)
        for e in steps(path):
            available[INDEX[e]] -= 1
        if min(available) >= 0:
            more = pack(tuple(available), tuple(left))
            if more is not None:
                return (path,) + more
    return None


def check_four():
    cuts = [
        [i for i, (a, b) in enumerate(EDGES) if ((mask >> a) ^ (mask >> b)) & 1]
        for mask in range(1, 8)
    ]
    good = 0
    for x in product(range(-3, 4), repeat=6):
        if any((s := sum(x[i] for i in cut)) < 0 or s % 2 for cut in cuts):
            continue
        supply = tuple(max(u, 0) for u in x)
        demand = tuple(max(-u, 0) for u in x)
        assert pack(supply, demand) is not None, x
        good += 1
    print(f"Four hubs: {good} even, cut-feasible vectors out of {7**6} packed")


def cells(m):
    """Return cell locations. EDGES[i] and EDGES[5-i] are opposite."""
    shares = [(m + k) // 3 for k in range(3)]
    out = []
    for i, share in enumerate(shares):
        a, b = EDGES[i], EDGES[5 - i]
        if all(s % 2 for s in shares) and i == 2:
            a, b = b, a
        out.extend([a] * ((share + 1) // 2) + [b] * (share // 2))
    return out


def check_counts():
    for m in range(601):
        loc = cells(m)
        assert len(loc) == m
        degree = [3 + 2 * sum(i in e for e in loc) for i in HUBS]
        assert max(degree) <= m + 5
        if m % 6 == 0:
            assert set(degree) == {m + 3}
        for i in range(3):
            s = loc.count(EDGES[i]) + loc.count(EDGES[5 - i])
            assert 3 * s - m <= 2
    bounds = []
    for k in range(1, 8):
        if k <= 6:
            bounds.append(((k + 1) // 2, 1 if k == 2 else Q(k + 1, 2)))
        if k >= 2:
            if k % 2 == 0:
                bound = Q(k, 2)
            else:
                bound = 1 if k == 3 else Q(k * k, 4 * (k // 2))
            bounds.append((k // 2, bound))
    worst = max(
        sum(t[1] for t in combo)
        for count in range(1, 4)
        for combo in combinations_with_replacement(bounds, count)
        if sum(t[0] for t in combo) <= 3
    )
    assert worst == Q(33, 8) and 3 * worst / (worst + 9) == Q(33, 35) < 1
    print("Counts for 0..600 cells and all residual component bounds checked")


def pairings(vertices):
    if not vertices:
        yield ()
        return
    for i, b in enumerate(vertices[1:], 1):
        for rest in pairings(vertices[1:i] + vertices[i + 1:]):
            yield ((vertices[0], b),) + rest


def route_pairing(loc, pairs):
    # Store concrete edges and walks to check the expansion after hub routing.
    graph = set(EDGES)
    cells_here = []
    for j, (a, b) in enumerate(loc):
        x = 4 + 2 * j
        y = x + 1
        graph.update([(a, x), (b, x), (a, y), (b, y), (x, y)])
        cells_here.append((a, b, x, y))
    closed = {(x, y) for _, _, x, y in cells_here if (x, y) in pairs}
    for bits in product(range(2), repeat=len(loc) - len(closed)):
        choices = iter(bits)
        home = list(range(len(pairs) * 2))
        supply = {e: [e] for e in EDGES}
        for a, b, x, y in cells_here:
            if (x, y) in closed:
                supply[a, b].extend([(a, x, b), (a, y, b)])
            else:
                if next(choices):
                    x, y = y, x
                home[x], home[y] = a, b
                supply[a, b].append((a, y, x, b))
        demands = {e: [] for e in EDGES}
        walks = list(closed)
        for x, y in pairs:
            if (x, y) in closed:
                continue
            a, b = home[x], home[y]
            if a == b:
                walks.append((x,) + ((a,) if a != x and a != y else ()) + (y,))
            elif a < b:
                demands[a, b].append((x, y))
            else:
                demands[b, a].append((y, x))
        packing = pack(tuple(map(len, supply.values())), tuple(map(len, demands.values())))
        if packing is None:
            continue
        for path in packing:
            x, y = demands[path[0], path[-1]].pop()
            walk = [x] if x == path[0] else [x, path[0]]
            for a, b in zip(path, path[1:]):
                segment = supply[edge(a, b)].pop()
                if a > b:
                    segment = segment[::-1]
                assert walk[-1] == segment[0] and b == segment[-1]
                walk.extend(segment[1:])
            if y != walk[-1]:
                walk.append(y)
            walks.append(tuple(walk))
        assert sorted(edge(w[0], w[-1]) for w in walks) == sorted(pairs)
        for walk in walks:
            for e in steps(walk):
                graph.remove(e)  # Raises on reuse or a nonexistent edge.
        return
    raise AssertionError((loc, pairs))


def check_pairings():
    totals = []
    for n in range(4, 13, 2):
        loc = cells((n - 4) // 2)
        total = 0
        for pairs in pairings(tuple(range(n))):
            route_pairing(loc, pairs)
            total += 1
        totals.append(total)
    assert totals == [3, 15, 105, 945, 10395]
    print(f"Expanded all {sum(totals)} pairings at orders 4, 6, 8, 10, 12")


def check_octahedron():
    # Check all labelled six-vertex possibilities after the degree and edge bounds.
    complete = list(combinations(range(6), 2))
    candidates = 0
    for missing in combinations(complete, 3):
        if max(Counter(v for e in missing for v in e).values()) <= 1:
            assert sorted(v for e in missing for v in e) == list(range(6))
            candidates += 1
    assert candidates == 15
    types = {"".join(map(str, e)) for e in complete if e[0] // 2 != e[1] // 2}
    transfers = set("02 13 04 05 14 15 25 35".split())
    special = {"02": "2", "13": "3"}
    schedule = [
        "02-14 03-25 04-13 05-24 12-35 15-34",
        "04-15 05-14",
        "02-13 03-12",
    ]
    for row in schedule:
        for pair in row.split():
            a, b = pair.split("-")
            assert a in types and b in types and set(a).isdisjoint(b)
            for u, v in product(a, b):
                t = "".join(sorted((u, v)))
                assert (t not in types or t in transfers
                        or special.get(a) == u or special.get(b) == v)
    # All counts are linear. Evaluate on the basis p, q-p, r-p of the cone.
    for p, q, r in [(1, 1, 1), (0, 1, 0), (0, 0, 1)]:
        mass = {e: (p, q, r)[3 - int(e[0]) // 2 - int(e[1]) // 2] for e in types}
        used = Counter()
        count = 0
        for row, amount in zip(schedule, [p, q - p, r - p]):
            for pair in row.split():
                for t in pair.split("-"):
                    used[t] += amount
                count += amount
        assert dict(used) == mass and 2 * count == sum(mass.values())
        double_resources = sum(mass[t] for t in transfers) + sum(mass[t] for t in special)
        assert 2 * count - double_resources == 2 * p
    print("Octahedron schedule, transfer cover and exact capacity gap checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    check_counts()
    check_four()
    check_pairings()
    check_octahedron()
