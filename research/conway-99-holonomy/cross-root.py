"""Small exact checks for cross-root.md. These do not test existence."""
from itertools import combinations, permutations
from math import factorial
from collections import Counter


def count_bounds():
    rows = {}
    for s in range(1, 4):
        for d in range(4, 9):
            options = []
            for t in range(4, min(d, 2 + 2 * s) + 1):
                # Upper bound from witnesses not in P, including unchanged rows.
                b = (0, t, t + 2, 2 * t, 2 * t)[d - t]
                e = max(0, 2 * t - min(t, 2 + 2 * s - t) - b)
                options.append(t * (8 - d) - min(4 * t, 2 * t * (t - 3) - e))
            rows[s, d] = min(options)
            assert rows[s, d] >= max(60 - 12 * d, 52 - 14 * s - 6 * d)
    for s in range(1, 4):
        print("s =", s, [rows[s, d] for d in range(4, 9)])
    for r in range(1, 37):
        assert max(r * (24 - r), 68 * r - r * r - 1008) > 0
    orders = Counter(next(i for i in range(1, 13) if pow(a, i, 13) == 1)
                     for a in range(2, 13))
    counts = {m: n * m ** (12 // m - 1) * factorial(12 // m - 1)
              for m, n in orders.items()}
    assert counts == {2: 3840, 3: 324, 4: 64, 6: 12, 12: 4}
    print("Frame bounds", counts)


def projectivities():
    # On the six points of P^1(F_5), using 5 as infinity.
    def det(x, y):
        if x == y:
            return 0
        if x == 5:
            return 1
        if y == 5:
            return -1
        return x - y

    def normalized(a, b, c, x):
        if x == b:
            return 5
        numerator = det(x, a) * det(c, b)
        denominator = det(x, b) * det(c, a)
        return numerator * pow(denominator, -1, 5) % 5

    return {tuple(normalized(a, b, c, x) for x in range(6))
            for a, b, c in permutations(range(6), 3)}


def arc_control():
    # Arcs of K5. Consecutive arcs without immediate reversal are adjacent.
    points = list(permutations(range(5), 2))
    n = [{j for j, (c, d) in enumerate(points) if (a == d) != (b == c)}
         for a, b in points]
    assert all(len(row) == 6 for row in n)
    common = Counter((j in n[i], len(n[i] & n[j])) for i, j in combinations(range(20), 2))
    assert common == {(True, 1): 60, (False, 2): 120, (False, 0): 10}

    def transport(a, b):
        c, = n[a] & n[b]
        image = {b: c, c: a}
        for u in n[a] - {b, c}:
            image[u], = (n[u] & n[b]) - {a}
        assert set(image.values()) == n[b]
        return image

    lab = {0: {5: 0, 6: 5, 7: 1, 8: 2, 12: 3, 16: 4}}
    group = projectivities()
    assert len(group) == 120
    queue = [0]
    for a in queue:
        for b in sorted(n[a]):
            moved = {v: lab[a][u] for u, v in transport(a, b).items()}
            if b not in lab:
                lab[b] = moved
                queue.append(b)
            change = {moved[v]: lab[b][v] for v in n[b]}
            assert tuple(change[i] for i in range(6)) in group
    assert len(lab) == 20

    # For each line use only its nearby rows to predict the relative charts
    # at each vertex with six contacts. Check against the true transports.
    lines = {frozenset({a, b} | (n[a] & n[b])) for a in range(20) for b in n[a]}
    assert len(lines) == 20
    verified = 0
    for line in lines:
        near = set.union(*(n[x] for x in line))
        for w in set(range(20)) - near:
            contacts = {u for u in near if w in n[u]}
            if len(contacts) != 6:
                continue
            pos = {}
            for u in contacts:
                pos[u] = {}
                for v in contacts - {u}:
                    if v in n[u]:
                        r = w
                    else:
                        r, = (n[u] & n[v]) - {w}
                    pos[u][v] = lab[u][r]
            for u, z in permutations(contacts, 2):
                known = sorted(contacts - {u, z})
                g, = [p for p in group
                      if all(p[pos[u][v]] == pos[z][v] for v in known[:3])]
                assert g[pos[u][known[3]]] == pos[z][known[3]]
                # u is known in the chart obtained by crossing zw.
                predicted = {r for r in n[u] if g[lab[u][r]] == pos[z][u]}
                assert predicted == n[u] & n[w]
                verified += 1
    assert verified == 1200
    print("K5 arc graph. Ordered chart comparisons", verified)


if __name__ == "__main__":
    count_bounds()
    arc_control()
