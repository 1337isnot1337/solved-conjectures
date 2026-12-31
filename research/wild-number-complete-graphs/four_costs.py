"""Exact failure counts and prices used by four_exceptions.py.

Teams A,B,C have numbers 0,1,2. Marks a,b,c,d,e,f,x have numbers
0 through 6. For each mark we store its mate, using 7+i for an unmarked
mate in team i. The six edge counts always use AA, AB, AC, BB, BC, CC.
"""
from collections import defaultdict
from functools import cache, lru_cache
from pathlib import Path
import re
from itertools import combinations, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("Enable assertions")

FILL = factorial(9)**3
UNIT = 10**6
TEAMS = range(3)
KINDS = tuple((i, j) for i in TEAMS for j in TEAMS if i <= j)
EDGES = tuple(combinations(range(7), 2))
REGULAR = (5, 0, 0)


def counts(home, diagonal):
    """Rotate a local diagonal to global coordinates and solve the degree equations."""
    d = tuple(diagonal[(i-home) % 3] for i in TEAMS)
    h = tuple(11 - (i == home) - 2*d[i] for i in TEAMS)
    return tuple(d[i] if i == j else sum(h)//2 - h[3-i-j] for i, j in KINDS)


def ends(edges):
    a, b, c, d, e, f = edges
    return 2*a+b+c, b+2*d+e, c+e+2*f


def regular_rows(rows):
    i, j, k = rows
    return 2*i+k, 2*j+i, 2*k+j


@cache
def unrestricted(rows):
    return prod(factorial(n) for n in regular_rows(rows))


@lru_cache(maxsize=1024)
def choices(count):
    return [(sub, tuple(n-k for n, k in zip(count, sub)),
             prod(comb(n, k) for n, k in zip(count, sub)))
            for sub in product(*(range(x+1) for x in count))]


@lru_cache(maxsize=512)
def edge_choices(edges):
    groups = defaultdict(list)
    for a, b, n in choices(edges):
        groups[ends(a)].append((a, b, n))
    return groups


@cache
def cuts(groups):
    # The last group is distinguished. Equal groups are still separate.
    for_last = []
    for mask in range(1 << (len(groups)-1)):
        side = tuple(v for i, v in enumerate(groups[:-1]) if (mask >> i) & 1) + (groups[-1],)
        for_last.append((side, tuple(map(sum, zip(*side)))))
    return for_last


@cache
def connected(rows, edges, groups):
    """Count connected fillings by subtracting proper components of the last group."""
    total = unrestricted(rows)
    for side, forced in cuts(groups):
        for take, rest, ways in choices(rows):
            if not any(take) or (not any(rest) and side == groups):
                continue
            needed = tuple(x-y for x, y in zip(regular_rows(take), forced))
            for a, _, n in edge_choices(edges).get(needed, ()):
                total -= ways*n*connected(take, a, side)*unrestricted(rest)
    assert 0 <= total <= unrestricted(rows)
    return total


@cache
def mark_data(mates):
    # Merge the two seed vertices and root according to the marked edges.
    names = [0, 1, 0, 1, 0, 1, 2]
    used = [0]*6
    inside = []
    for m, other in enumerate(mates):
        if other < 7:
            assert m != other and mates[other] == m
            if m > other:
                continue
            inside.append((m, other))
            names = [names[m] if t == names[other] else t for t in names]
        if m != 6 and other != 6:
            j = other-7 if other >= 7 else other//2
            used[KINDS.index(tuple(sorted((m//2, j))))] += 1
    groups = tuple(sorted(tuple(sum(mates[k] == j+7 and names[k] == l for k in range(7))
                                for j in TEAMS) for l in set(names)))
    return tuple(used), groups, tuple(inside)


def rotations(edges, groups):
    for _ in TEAMS:
        code = sum(n << (4*i) for i, n in enumerate(edges))
        x = sorted(a+10*b+100*c for a, b, c in groups)
        yield (*x, *([0]*(3-len(x))), code)
        a, b, c, d, e, f = edges
        edges = (d, e, b, f, c, a)
        groups = tuple((j, k, i) for i, j, k in groups)


values = {}


@cache
def loss(edges, groups):
    assert tuple(x+sum(v[j] for v in groups) for j, x in enumerate(ends(edges))) == (9, 9, 9)
    hits = connected((3, 3, 3), edges, groups)
    result = UNIT - hits*UNIT//FILL
    assert values.setdefault(min(rotations(edges, groups)), result) == result
    return result


@cache
def failures(all_edges, mates):
    """Two orientations, rounded up to parts per million. None marks a closed group."""
    used, groups, _ = mark_data(mates)
    edges = tuple(x-y for x, y in zip(all_edges, used))
    assert min(edges) >= 0
    if (0, 0, 0) in groups:
        return None
    reverse = tuple(edges[j] for j in (0, 2, 1, 5, 4, 3))
    return loss(edges, groups), loss(reverse, tuple(sorted((i, k, j) for i, j, k in groups)))


def matching(all_edges, fixed):
    """Complete a partially marked matching in a canonical labelling, if possible.

    fixed is a dictionary. As for a full placement, values 7+t designate
    distinct, still unmarked mates on team t. Mark x must be present.
    """
    remaining = list(all_edges)
    label = tuple(11*(m//2)+m%2 for m in range(6)) + (33,)
    named = {label[j] for j in fixed}
    free = [[k for k in range(11*i, 11*i+11) if k not in named] for i in TEAMS]
    choices = tuple(tuple(v) for v in free)
    mate = [-1]*34

    def add(a, b):
        assert a != b and mate[a] == mate[b] == -1
        mate[a], mate[b] = b, a

    for mark, j in fixed.items():
        if j < 7:
            assert fixed[j] == mark
            if mark > j:
                continue
            other = label[j]
        else:
            other = free[j-7].pop()
        v = label[mark]
        add(v, other)
        if max(v, other) != 33:
            remaining[KINDS.index(tuple(sorted((v//11, other//11))))] -= 1
    if min(remaining) < 0:
        return None
    for (i, j), n in zip(KINDS, remaining):
        for _ in range(n):
            add(free[i].pop(), free[j].pop())
    assert min(mate) >= 0 and mate[33] < 33
    return tuple(mate), choices, label


def record(mate, points):
    index = {v: i for i, v in enumerate(points)}
    return tuple(index.get(mate[v], 7+mate[v]//11) for v in points)


@cache
def price(mates):
    # The middle team has no internal or root charge.
    cost = 0
    for i, j in mark_data(mates)[2]:
        if j == 6:
            if i//2 != 1:
                cost -= 11223
        elif i//2 == j//2:
            if i//2 != 1:
                cost -= 5277
        elif (i//2, j//2) == (0, 2):
            cost += 21545 if i % 2 == j % 2 else -2497
        else:
            cost += 21202 if i % 2 == j % 2 else -2182
    return cost


def check_table():
    """Read back all component costs and check the index used for memoization."""
    source = Path(__file__).resolve().with_name("WildFourthStore.lean").read_text()
    rows = re.findall(r"^  \| (\d+) => 0x([0-9a-f]+)$", source, re.M)
    shifts = int(source.split("def shifts := 0x")[1].split()[0], 16)
    assert len(rows) == 128 and len(values) == 1995
    words = []
    for i, text in rows:
        line = int(text, 16)
        assert int(i)*16 == len(words) and line < 1 << (76*16)
        words.extend((line >> (76*j)) % (1 << 76) for j in range(16))
    used = set()
    for (x, y, z, e), result in values.items():
        key = e + ((x+1000*(y+1000*z)) << 24)
        pos = (key % 10009 + ((shifts >> (11*(key % 503))) % 2048)) % 2048
        assert pos not in used and words[pos] == (key << 20) + result
        used.add(pos)
    assert sum(bool(n) for n in words) == len(used)
    print("Component costs agree with the Lean table at all", len(used), "occupied positions")
