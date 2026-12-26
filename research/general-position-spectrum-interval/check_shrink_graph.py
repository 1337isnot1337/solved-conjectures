"""Independent graph-level regression for shrinking independent twin profiles.

Vertices 0,...,r-1 form X. The next s vertices form Y. Every remaining
vertex has no neighbour in X. All edges outside X are independently absent
or oriented in either direction. Sort the profiles to quotient by permuting X.
"""
from itertools import combinations, combinations_with_replacement, product


def check(test, *why):
    if not test:
        raise ValueError(why)


def moves(rows, s):
    columns = [sum(1 << i for i, row in enumerate(rows) if row >> j & 1)
               for j in range(s)]
    for i, row in enumerate(rows):
        if i and row == rows[i-1]:
            continue  # equivalent move on an interchangeable vertex
        heads = [b for b in columns if any(b & ~a == 1 << i for a in columns)]
        new = sum(1 << j for j, c in enumerate(columns)
                  if any(b & ~c == 0 for b in heads))
        check(new & ~row == 0, rows, i, new)
        if new != row:
            yield i, rows[:i] + (new,) + rows[i+1:]


def evaluate(rows, s, n, rest):
    """Floyd-Warshall distances, then exact general position on V and X."""
    r = len(rows)
    d = [[n] * n for _ in range(n)]
    for x in range(n):
        d[x][x] = 0
    for a, b in rest:
        d[a][b] = 1
    for x, row in enumerate(rows):
        for j in range(s):
            if row >> j & 1:
                d[x][r+j] = 1
            else:
                d[r+j][x] = 1
    for k in range(n):
        for dx in d:
            if dx[k] < n:
                for j, h in enumerate(d[k]):
                    if dx[k] + h < dx[j]:
                        dx[j] = dx[k] + h
    bad = set()
    for a in range(n):
        for b, distance in enumerate(d[a]):
            if 2 <= distance < n:
                for c in range(n):
                    if c != a and c != b and d[a][c] + d[c][b] == distance:
                        bad.add((1 << a) | (1 << b) | (1 << c))

    def gp(size):
        for k in range(size, -1, -1):
            for subset in combinations(range(size), k):
                mask = sum(1 << x for x in subset)
                if all(mask & triple != triple for triple in bad):
                    return k

    return d, gp(n), gp(r)


def test(n, r, s):
    pairs = list(combinations(range(r, n), 2))
    total = switches = terminal = 0
    for rows in combinations_with_replacement(range(1 << s), r):
        changes = list(moves(rows, s))
        for signs in product((-1, 0, 1), repeat=len(pairs)):
            rest = [edge[::sign] for edge, sign in zip(pairs, signs) if sign]
            d, g, gx = evaluate(rows, s, n, rest)
            total += 1
            if not changes:
                terminal += 1
                check(s*gx >= 2*r, n, rows, s, rest, gx)
            for i, changed in changes:
                e, h, _ = evaluate(changed, s, n, rest)
                switches += 1
                check(all(d[a][b] == e[a][b]
                          for a in range(n) if a != i
                          for b in range(n) if b != i), n, rows, s, rest, i)
                check(abs(g-h) <= 1, n, rows, s, rest, i, g, h)
    return total, switches, terminal


if __name__ == "__main__":
    cases = [(n, r, s) for n in range(4, 7) for r in range(2, n-1)
             for s in range(2, n-r+1)]
    cases += [(r+2, r, 2) for r in range(5, 9)] + [(8, 5, 3)]
    counts = []
    for n, r, s in cases:
        stats = test(n, r, s)
        print((n, r, s), stats, flush=True)
        counts.append(stats)
    totals = tuple(map(sum, zip(*counts)))
    check(totals == (160554, 78603, 98742), totals)
    print("Orientations, switches, terminal orientations", totals)
