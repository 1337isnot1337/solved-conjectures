"""Exact support check for a point with mixed colors at a cut.

OpenAI Codex and Cinna Davis, 27 December 2026. Python 3.10 or later.
The two sides are 0,1. Colors 0,1,2 are internal and 3,4,5 are crossing.
A cell is the color from the exceptional point plus six times the side.
"""
from functools import cache
from itertools import combinations_with_replacement, permutations, product

R = (0, 1, 2)
B = (3, 4, 5)
COLORS = R + B
RELABEL = tuple(permutations(R))
BBB = 1 << 9


def bit(i, j):
    return 1 << (3*i + j)


@cache
def triangle(a, b, c):
    """RRB gives a positive bit. RBB gives minus its complementary bit."""
    if len({a, b, c}) < 3:
        return 0
    i, j, k = sorted((a, b, c))
    if k < 3:
        return 0
    if i >= 3:
        return BBB
    if j < 3:
        return bit(3-i-j, k-3)
    return -bit(i, 9-j-k)


def profiles():
    """m holds the RRB palettes at the exceptional point.
    s[a] is 0,1,2 if color a is absent, split, or entirely on side zero.
    """
    seen = set()
    for m in range(512):
        for s in product(R, repeat=6):
            if (m, s) in seen or not any(s[:3]):
                continue
            if s[:3].count(2) > 1 or s[3:].count(0) > 1:
                continue
            if 1 in s:
                if s.count(0) >= 3 or s.count(2) >= 3:
                    continue
            elif s.count(2) != 3:
                continue
            # Opposite-side cells of different internal colors force RRB.
            if any(s[i] and s[j] != 2 and not (m & (7 << (3*(3-i-j))))
                   for i, j in permutations(R, 2)):
                continue
            for p, q in product(RELABEL, repeat=2):
                image = sum(bit(p[i], q[j]) for i, j in product(R, repeat=2)
                            if m & bit(i, j))
                z = [0] * 6
                for i in R:
                    z[p[i]], z[q[i]+3] = s[i], s[i+3]
                seen.add((image, tuple(z)))
            yield m, s


@cache
def matched(edges):
    """Union of the perfect matchings of a bipartite support on 6+6.

    A state records the columns used by a matching of the first rows.
    It stores the union of all edges of matchings attaining that state.
    """
    states = [None] * 64
    states[0] = 0
    for used in range(63):
        if states[used] is None:
            continue
        offset = 6 * used.bit_count()
        free = (edges >> offset) & 63 & ~used
        while free:
            col = free & -free
            free -= col
            nxt = used | col
            states[nxt] = (states[nxt] or 0) | states[used] | (col << offset)
    return states[63] or 0


def edge(a, b):
    return 1 << (6*a + b)


def tags(m, a):
    """Possible actual RRB tags at a point seeing the exceptional one in a."""
    cols = []
    for j in R:
        opts = [0]
        for i in R:
            if i != a and (a < 3 or a == j+3) and m & bit(i, j):
                opts.append(bit(i, j))
        cols.append(opts)
    return map(sum, product(*cols))


def colors(x, y):
    return R if x//6 == y//6 else B


def trim(role, options, cells):
    """Filter (target cell, incident color) by the two-row comparison."""
    x, tag = role
    mask = 0
    for y, c in options:
        mask |= edge(y % 6, c)
    ok = matched(mask)
    left = {(y, c) for y, c in options if ok & edge(y % 6, c)}
    if {y for y, c in left} != cells:
        return set()
    actual = 0
    for y, c in left:
        actual |= max(0, triangle(x % 6, y % 6, c))
    return left if actual == tag else set()


def initial(m, cells):
    rows = {}
    for x in cells:
        for tag in tags(m, x % 6):
            options = set()
            for y in cells:
                for c in colors(x, y):
                    t = triangle(x % 6, y % 6, c)
                    if t > 0 and not (t & tag):
                        continue
                    if t < 0 and (-t & m):
                        continue
                    options.add((y, c))
            row = trim((x, tag), options, cells)
            if row:
                rows[x, tag] = row
    # Reciprocity between the cells before making pairs of roles.
    while True:
        possible = {(y, x, c) for (x, _), row in rows.items() for y, c in row}
        smaller = {}
        for role, row in rows.items():
            options = {(y, c) for y, c in row if (role[0], y, c) in possible}
            left = trim(role, options, cells)
            if left:
                smaller[role] = left
        if smaller == rows:
            return rows
        rows = smaller


def pair_test(u, v, c, roles, pairs, cells):
    """Try every possible third point and filter its three projections."""
    x, t = u
    y, s = v
    outcomes = set()
    for w in roles:
        z, h = w
        for a in pairs[u, w]:
            for b in pairs[v, w]:
                p = triangle(c, a, b)
                if p < 0 and (-p & (t | s | h)):
                    continue
                outcomes.add((z, a, b))
    while outcomes:
        left = trim(u, {(z, a) for z, a, b in outcomes}, cells)
        right = trim(v, {(z, b) for z, a, b in outcomes}, cells)
        # The observed edge also belongs to both one-point supports.
        if (y, c) not in left or (x, c) not in right:
            return False
        mask = 0
        for z, a, b in outcomes:
            mask |= edge(a, b)
        common = matched(mask)
        kept = {(z, a, b) for z, a, b in outcomes
                if (z, a) in left and (z, b) in right and common & edge(a, b)}
        if kept == outcomes:
            return True
        outcomes = kept
    return False


def complete(m, roles, cells):
    actual = 0
    for x, t in roles:
        actual |= t
    return actual == m and {x for x, t in roles} == cells


def survives(m, rows, cells):
    roles = sorted(rows)
    pairs = {}
    for u, v in product(roles, repeat=2):
        x, y = u[0], v[0]
        pairs[u, v] = {c for c in colors(x, y)
                       if (y, c) in rows[u] and (x, c) in rows[v]}
    while complete(m, roles, cells):
        smaller = {}
        for u in roles:
            row = {(v[0], c) for v in roles for c in pairs[u, v]}
            left = trim(u, row, cells)
            if left:
                smaller[u] = left
        roles = sorted(smaller)
        changed = False
        for u, v in combinations_with_replacement(roles, 2):
            keep = {c for c in pairs[u, v]
                    if (v[0], c) in smaller[u] and (u[0], c) in smaller[v]
                    and pair_test(u, v, c, roles, pairs, cells)}
            if pairs[u, v] != keep:
                pairs[u, v] = pairs[v, u] = keep
                changed = True
        if not changed:
            return complete(m, roles, cells)
    return False


def main():
    start = middle = 0
    remaining = []
    for m, s in profiles():
        start += 1
        cells = {a+6*i for a in COLORS for i in (0, 1) if s[a] != 2*i}
        rows = initial(m, cells)
        if not complete(m, rows, cells):
            continue
        middle += 1
        if survives(m, rows, cells):
            remaining.append((m, ''.join(map(str, s))))
    print("profiles", start, "after initial test", middle)
    print("remaining", remaining)
    if remaining:
        raise ValueError("unresolved profiles")


if __name__ == "__main__":
    main()
