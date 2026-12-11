"""Exact checks for the six-uniform initial interval. Run with Python 3."""

from fractions import Fraction as F
from itertools import product
from math import prod


def constants():
    # Endpoint of the convexity argument for the extra term.
    z = F(1, 8)
    q, scale, t = 1 + z, 1 + z / 3, 1 - z
    assert (q / 2) ** 2 * (3 * scale / 4) ** 4 < z
    ratio = q * scale / (27 * t**2)
    assert ratio == F(25, 441)
    a = F(7, 4)
    assert ratio * a * (3 - a) ** 3 < (4 - a) * (a - 1) ** 2 / 4 == F(81, 256)
    assert ratio * a == F(25, 252) < F(1, 10)

    # Minimum, total mass and telescoping margins in the cyclic estimate.
    c = F(11, 20)
    assert c**2 / 3 > F(1, 10)
    assert 1 / (1 - c) == F(20, 9)
    assert (2 - c / (1 - c)) * F(2, 3) > F(1, 2)
    assert F(5, 18) - F(1, 100) > F(2, 9)
    assert (1 - c) / 100 == F(9, 2000)
    assert (13 - F(18, 10)) ** 2 > 5**2 * 5

    # Worst ends of the coefficient box in Li and Liu, Theorem 3.6.
    lo, hi, copies = F(9999, 10000), F(10001, 10000), 2**16
    assert (153 * 10**6 + 31) * copies + 1 == 10027010031617
    assert F(999, 100) < 10 * lo / hi < 10 * hi / lo < F(1001, 100)
    assert 10**6 * copies * lo > 2500 * (100 * copies * hi + hi)
    assert 1750 * hi < 9 * copies * lo


def example(n):
    # Small list of single-edge components, with a repeated entry.
    a = [f"a{i}" for i in range(n)]
    b = [f"b{i}" for i in range(n)]
    colors = list("hijk")
    triples = ["hij", "hik", "hij"]
    edges = set()

    def add(vertices):
        edge = frozenset(vertices)
        assert len(edge) == 6 and edge not in edges
        edges.add(edge)

    for i in range(n):
        for selector, pivot, near, other in (
            ("u", a[i], b[i], b),
            ("v", b[i], a[(i + 1) % n], a),
        ):
            for x, y in product(["c", near], (set(other) - {near}) | set(colors)):
                add(["t1", "t2", selector, pivot, x, y])
    for j, triple in enumerate(triples):
        add(["u", "v", a[j], *triple])
    assert len(edges) == 4 * n * (n + 3) + len(triples)

    for balanced in (True, False):
        s = F(1, 2) if balanced else F(2, 7)
        w = {"t1": 1, "t2": 1, "u": s, "v": 1 - s}
        if balanced:
            w.update(dict.fromkeys(a + b, F(1, n)))
            w.update(dict.fromkeys(colors, F(1, 4 * n)))
            w["c"] = 1 - F(1, n)
        else:
            core = a + ["c"] + b + colors
            w.update({k: F(6 * i, len(core) * (len(core) + 1)) for i, k in enumerate(core, 1)})
        assert sum(w.values()) == 6
        value = sum(prod(w[k] for k in e) for e in edges)
        A, B, D = (sum(w[k] for k in group) for group in (a, b, colors))
        ha, hb = (A + D - w["c"]) / 2, (B + D - w["c"]) / 2
        loss = s * (4 - A) * (A - 1) ** 2 / 4 + (1 - s) * (4 - B) * (B - 1) ** 2 / 4
        loss += sum(s * w[x] * (w[y] - hb) ** 2 for x, y in zip(a, b))
        loss += sum((1 - s) * w[x] * (w[y] - ha) ** 2 for x, y in zip(b, a[1:] + a[:1]))
        extra = sum(w[a[j]] * prod(w[k] for k in e) for j, e in enumerate(triples))
        assert value == 1 - loss + s * (1 - s) * extra
        if balanced:
            assert value == 1 + len(triples) * F(3, 4) ** 3 / (108 * n**4)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    constants()
    for size in (3, 4, 11):
        example(size)
    print("Scalar bounds, coefficient box and six exact edge evaluations passed.")
