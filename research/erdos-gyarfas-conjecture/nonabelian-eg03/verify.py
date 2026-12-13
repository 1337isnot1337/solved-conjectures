"""Finite checks in HAAR.md. Run with ordinary Python 3, without -O."""

from itertools import combinations, product
from math import gcd, lcm

if not __debug__:
    raise SystemExit("Run without -O to enable the checks.")


def cyclic_cases():
    # Among u, 2u, 4u, 8u there is a zero or an equality up to sign.
    bounds = {2, 4, 8}
    for j in (1, 2, 3):
        for i in range(j):
            bounds.update((2**j - 2**i, 2**j + 2**i))
    orders = {k for b in bounds for k in range(2, b + 1) if b % k == 0}
    cases = set()
    for n in {lcm(*ab) for ab in product(orders, repeat=2)}:
        for a, b in combinations(range(1, n), 2):
            if gcd(a, b, n) != 1:
                continue
            ports = (0, a, b)
            diffs = {(u - v) % n for u, v in product(ports, repeat=2)}
            if all(2 * t % n in diffs for t in diffs):
                cases.add((n, min(tuple(sorted(k * (u - v) % n for u in ports))
                                  for v in ports for k in range(1, n)
                                  if gcd(k, n) == 1)))
    assert cases == {(n, (0, 1, s)) for n, s in
                     [(3, 2), (4, 2), (5, 2), (6, 2), (6, 3), (7, 3)]}
    print("Cyclic cases", sorted(cases))


def theta(words, start, move):
    m = len(words[0])
    assert len(words) == 3 and m >= 2 and m & (m - 1) == 0
    vertices = [(0, start)]
    ends = []
    for word in words:
        assert len(word) == m
        g = start
        for i, port in enumerate(word):
            assert port in "1xy"
            g = move(g, port, (-1)**i)
            if i < m - 1:
                vertices.append(((i + 1) % 2, g))
        ends.append(g)
    assert len(set(ends)) == 1
    vertices.append((0, ends[0]))
    assert len(set(vertices)) == len(vertices) == 3 * m - 1
    return vertices


def small_abelian():
    for n, words in [(3, ("yx", "1y", "x1")), (6, ("x1y1", "y1yx", "1yxy"))]:
        theta(words, 0, lambda i, c, s: (i + s * "1xy".index(c)) % n)
    theta(("y1x1", "1xyx", "xy1y"), (0, 0),
          lambda u, c, s: ((u[0] + s * (c == "x")) % 3, (u[1] + s * (c == "y")) % 3))

    # Two rows over F_3^2. Scalar digits are coordinates in the basis v, w.
    arms = ("A00 A10 B10 B11 B12 A12", "A00 A20 B20 B22 A22 A12",
            "A00 B00 B01 B02 A02 A12")
    seen = {"A00", "A12"}
    for arm in arms:
        path = arm.split()
        assert path[0] == "A00" and path[-1] == "A12"
        length = 0
        for u, v in zip(path, path[1:]):
            if u[0] == v[0]:
                i = 1 if u[0] == "A" else 2
                assert u[i] != v[i] and u[3-i] == v[3-i]
                length += 2
            else:
                assert {u[0], v[0]} == {"A", "B"} and u[1:] == v[1:]
                length += 1
        assert length == 8
        for u in path[1:-1]:
            assert u not in seen
            seen.add(u)
    print("Small abelian and two-row paths checked")


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * a * determinant([r[:i] + r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]) if a)


def normalize(v):
    return tuple(a - v[-1] for a in v)


def norm(g):
    # Rows of multiplication by g on 1,...,z^(d-2) modulo 1+...+z^(d-1).
    return abs(determinant([normalize(g[-j:] + g[:-j])[:-1]
                            for j in range(len(g) - 1)]))


def affine(n, s, d, words, expected):
    def move(point, c, sign):
        i, v = point
        step = {"1": 0, "x": 1, "y": s}[c]
        j = (i + step * sign) % n
        if c == "y":
            w = list(v)
            w[(i if sign == 1 else j) % d] += sign
            v = normalize(w)
        return j, v

    points = theta(words, (0, (0,) * d), move)
    guards = [tuple(a - b for a, b in zip(u, v))
              for (t, (i, u)), (r, (j, v)) in combinations(points, 2)
              if t == r and i == j]
    norms = {norm(g) for g in guards}
    assert norms == expected
    print(f"C{n}, s={s}, d={d}: {len(points)} vertices, "
          f"{len(guards)} comparisons, absolute norms {sorted(norms)}")


def central_cases():
    def collect(state, c, sign):
        i, j, k = state
        if c == "x":
            return i + sign, j, k - sign * j
        return i, j + sign * (c == "y"), k

    paths = theta(("y1yx1yxy", "1x1yx1y1", "xyx1yx1x"), (0, 0, 0), collect)
    assert all(-1 <= i <= 2 and -1 <= j <= 2 for t, (i, j, k) in paths)
    for (t, (i, j, k)), (u, (a, b, c)) in combinations(paths, 2):
        if (t, i, j) == (u, a, b):
            assert abs(k - c) == 1

    def small(state, port, sign):
        i, j, k = collect((*state, 0), port, sign)
        return (i + 2 * k) % 4, j

    paths = theta(("y1x1xy1y", "1yxy1xy1", "xyxyx1yx"), (0, 0), small)
    assert all(-2 <= j <= 1 for t, (i, j) in paths)

    def quaternion(state, port, sign):
        i, j = small(state, port, sign)
        return (i + 2 * (j // 2)) % 4, j % 2

    theta(("y1y1", "1x1x", "xyxy"), (0, 0), quaternion)
    print("Central intersection paths checked")


if __name__ == "__main__":
    cyclic_cases()
    small_abelian()
    affine(6, 3, 3, ("y1x1y1yx", "1x1y1yxy", "x1y1xyx1"), {1, 3, 4})
    affine(5, 2, 5, ("y1x1x1x1x1y1xy1y", "1yxyx1y1x1y1x1x1", "x1yx1x1x1x1y1x1x"), {1, 5})
    affine(7, 3, 7, ("y1x1x1xy1xyx1xyx", "1x1xyxyxy1x1x1xy", "x1x1y1x1x1y1x1x1"), {1, 7})
    central_cases()
