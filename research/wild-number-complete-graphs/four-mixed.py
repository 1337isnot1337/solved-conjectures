"""Verify the quartet selection from the output of four-mixed.cpp, Python 3.10+."""

from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import sys


def check(ok):
    if not ok:
        raise ValueError("four-mixed check failed")


def read_table(source):
    ids = list(map(int, next(source).split()))
    check(len(ids) == len(set(ids)) == 69)
    rows = []
    for _ in range(24 * 1350):
        row = tuple(map(int, next(source).split()))
        check(len(row) == len(ids) + 3)
        rows.append(row)
    extra = set()
    for _ in range(7):
        tag, *query = next(source).split()
        check(tag == "pass" and len(query) == 5)
        extra.add(tuple(map(int, query)))
    check(len(extra) == 7 and not source.read().strip())
    columns = list(zip(*rows))
    return columns[:3], dict(zip(ids, columns[3:])), extra


# A marker is an exceptional colour on a cross edge, or -1 for regular.
def has(mask, colour):
    return (mask >> colour) & 1


@cache
def works(plain, h, i, j, k):
    if (plain, h, i, j, k) in weighted:
        return True
    # An absent role has no matching disjoint from the exposed F.
    if any(v not in costs for v in (h, i, j, k)):
        return True
    return all(a + b + c + d < cap for cap, a, b, c, d in
               zip(left[plain - 2], costs[h], costs[i], costs[j], costs[k]))


def usable(rs, f, a, x, y):
    # Try both orders of b and c, with F on ab and G on ac.
    for (b, u), (c, v) in ((x, y), (y, x)):
        roles = []
        for t, r in enumerate(rs):
            q = 3 if t == f else 5 if t == u else 9 if t == v else 0
            s = sum(has(m, t) << n for n, m in enumerate((12, a, b, c)))
            roles.append(256 * r + 16 * q + s)
        plain = 4 - (u == -1) - (v == -1)
        if works(plain, *sorted(roles)):
            return True
    return False


def blockable(choices):
    """Can one alternative per pair use pairwise disjoint resources?"""
    if not choices:
        return True
    first = min(range(len(choices)), key=lambda t: len(choices[t]))
    for used in choices[first]:
        rest = [[option for option in row if not option & used]
                for t, row in enumerate(choices) if t != first]
        if all(rest) and blockable(rest):
            return True
    return False


@cache
def could_fail(rs, f, a, points):
    choices = []
    for i, j in combinations(range(6), 2):
        if not usable(rs, f, a, points[i], points[j]):
            continue
        (b, u), (c, v) = points[i], points[j]
        # An equality uses one regular z-edge and one regular a-edge.
        reasons = []
        if u == -1:
            reasons.append((1 << i) | (1 << (6 + j)))
        if v == -1:
            reasons.append((1 << j) | (1 << (6 + i)))
        # Alternatively bc can be exceptional in a colour internal at both.
        for k in range(4):
            if not has(b | c, k):
                reasons.append(((1 << i) | (1 << j)) << (12 + 6 * k))
        choices.append(reasons)
    return blockable(choices)


labels = [x for x in range(16) if x.bit_count() == 2]


def blue_rows(rs):
    rows = set()
    for B in combinations_with_replacement(labels, 8):
        if any(sum(has(b, t) for b in B) != 8 - 2 * rs[t] for t in range(4)):
            continue
        # Two colours with a single internal blue edge cannot demand the same edge.
        if any(sum(r == 1 and not has(b | c, t) for t, r in enumerate(rs)) > 1
               for b, c in combinations(B, 2)):
            continue
        for i, j in permutations(range(8), 2):
            if has(B[i], 2) and has(B[j], 3):
                rows.add(tuple(sorted((b, 2 if k == i else 3 if k == j else -1)
                                      for k, b in enumerate(B))))
    return rows


def blocked_neighbours(rs, f, row):
    # The other internal colour at z cannot also require za.
    for a in labels:
        if has(a, f) or (rs[1-f] == 1 and not has(a, 1-f)):
            continue
        u, v = [k for k in range(4) if has(a, k)]
        for i, j in permutations(range(8), 2):
            if not (has(row[i][0], u) and has(row[j][0], v)):
                continue
            if row[i][1] == u or row[j][1] == v:
                continue
            points = tuple(row[t] for t in range(8) if t not in (i, j))
            if could_fail(rs, f, a, points):
                yield {u: i, v: j}


def main():
    profiles = 0
    for rs in product((1, 2, 3), repeat=4):
        if sum(rs) != 8 or rs[0] > rs[1] or rs[2] > rs[3]:
            continue
        rows = blue_rows(rs)
        profiles += 1
        for row in rows:
            for U, V in product(*(blocked_neighbours(rs, f, row) for f in (0, 1))):
                check(any(U[t] == V[t] for t in U.keys() & V.keys()))
        print(rs, len(rows), "blue rows passed")
    check(profiles == 8)
    print(could_fail.cache_info().currsize, "different local tests")
    print(works.cache_info().currsize, "different price queries")


if __name__ == "__main__":
    left, costs, weighted = read_table(sys.stdin)
    main()
