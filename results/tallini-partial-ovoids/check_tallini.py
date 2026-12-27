"""Small examples for the two projection counts. No finite reduction is used."""

from collections import Counter
from itertools import combinations, product
from math import comb


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def scale(k, point, q):
    return tuple(k * x % q for x in point)


def directions(q):
    return [(0, 1)] + [(1, i) for i in range(q)]


def plane_sections(q):
    """Exhaust the affine sets choosing one vector on each of q+1 rays."""
    rays = directions(q)
    histogram = Counter()
    for scales in product(range(1, q), repeat=q + 1):
        points = [scale(m, y, q) for m, y in zip(scales, rays)]
        fibres = [Counter(det(v, y) % q for v in points) for y in rays]
        assert all(f[0] == 1 for f in fibres)
        if any(max(f.values()) > 3 for f in fibres):
            continue
        triples = sum(fibre == 3 for f in fibres for fibre in f.values())
        assert triples >= (q - 1) // 2
        histogram[triples] += 1
    assert histogram
    return dict(sorted(histogram.items()))


def sample_array(q, holes):
    """Find one small feasible array. The first three directions are at infinity."""
    y_list = directions(q)
    x_list = y_list[3:]
    cells = list(product(x_list, y_list))
    entries = {}

    def search(i, remaining):
        if remaining == len(cells) - i:
            return True
        x, y = cells[i]
        for k in range(1, q):
            if all((det(x, u) + k * j * det(y, v)) % q
                   for (u, v), j in entries.items()):
                entries[x, y] = k
                if search(i + 1, remaining):
                    return True
                del entries[x, y]
        return remaining > 0 and search(i + 1, remaining - 1)

    assert search(0, holes)
    return entries


def check_array(q, holes):
    rays = directions(q)
    infinity, x_list, y_list = rays[:3], rays[3:], rays
    r, s = len(x_list), len(y_list)
    entries = sample_array(q, holes)
    assert len(entries) == r * s - holes
    points = [(x, (0, 0)) for x in infinity]
    points += [(x, scale(k, y, q)) for (x, y), k in entries.items()]
    assert all((det(x, u) + det(y, v)) % q
               for (x, y), (u, v) in combinations(points, 2))
    rows = {x: [] for x in x_list}
    cols = {y: [] for y in y_list}
    for (x, y), k in entries.items():
        rows[x].append(scale(k, y, q))
        cols[y].append(scale(pow(k, -1, q), x, q))
    a = [s - len(row) for row in rows.values()]
    b = [r - len(col) for col in cols.values()]
    omitted = sum(det(t, u) % q == det(t, v) % q
                  for t in infinity for col in cols.values()
                  for u, v in combinations(col, 2))
    lengths = pairs = triples = unused = 0
    for x, y in product(x_list, y_list):
        left = Counter(det(v, y) % q for v in rows[x])
        right = Counter(-det(x, u) % q for u in cols[y])
        present = int((x, y) in entries)
        assert left.pop(0, 0) == right.pop(0, 0) == present
        assert left.keys().isdisjoint(right)
        f = left + right
        assert max(f.values(), default=0) <= 3
        lengths += sum(f.values())
        pairs += sum(comb(k, 2) for k in f.values())
        triples += sum(comb(k, 3) for k in f.values())
        unused += q - 1 - len(f)
    assert lengths == (r + s - 2) * (r * s - holes)
    assert pairs == lengths - r * s * (q - 1) + triples + unused
    assert pairs + omitted == (r * comb(s, 2) + s * comb(r, 2)
                               - (r + s - 2) * holes
                               + sum(comb(k, 2) for k in a + b))
    return len(points), pairs, triples, omitted, unused


def check_surpluses():
    for q in range(5, 1002, 2):
        r, s = q - 2, q + 1
        t = (q + 2) // 3
        assert 2 * (r * t + s * (t - 1)) > r * s
        if q == 5:
            continue
        t, d = (q - 1) // 2, (q - 3) // 2
        assert 2 * (r * t + s * (t - 1) - (2 * t - 1) * d) - r * s == q - 5
        if q == 7:
            for k in range(1, d + 1):
                assert (7 - k) * (91 + 63 * k) > 8 * (43 - k) * k
        else:
            assert q - 1 - d >= 5 and q - 2 - d > d


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to keep assertions enabled.")
    check_surpluses()
    for prime, missing in [(3, 0), (5, 3)]:
        print("order", prime, "section histogram", plane_sections(prime))
        print("size, pairs, triples, omitted, unused", check_array(prime, missing))
