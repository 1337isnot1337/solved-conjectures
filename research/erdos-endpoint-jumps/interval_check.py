"""Exact arithmetic and edge checks for the five-uniform initial interval."""

from fractions import Fraction as F
from itertools import product
from math import prod


def constants():
    # Values at three points determine the quadratic deficit identity.
    for x in (-1, 0, 1):
        assert 10 * ((1 + x) ** 2 - 4 * x**2) - 27 * (1 - x**2) == -(1 - x) * (17 - 3 * x)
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
    a = [f"a{i}" for i in range(n)]
    b = [f"b{i}" for i in range(n)]
    colors = list("hijk")
    triples = ["hij", "hik", "hij"]  # Repeated components use distinct pairs.
    u = [f"u{i}" for i in range(len(triples))]
    edges = set()

    def change(vertices, remove=False):
        edge = frozenset(vertices)
        assert len(edge) == 5 and (edge in edges) == remove
        if remove:
            edges.remove(edge)
        else:
            edges.add(edge)

    for i in range(n):
        for selectors, pivot, near, other in (
            (u, a[i], b[i], b),
            (["v"], b[i], a[(i + 1) % n], a),
        ):
            for row in product(["w0", "w1"], selectors, [pivot], ["c", near], (set(other) - {near}) | set(colors)):
                change(row)
    for j, triple in enumerate(triples):
        common = [a[j], b[(j + 1) % n], "c"]
        for pair in product(["w0", "w1"], u + ["v"]):
            change(common + list(pair), remove=True)
        for pair in product([u[j], "w1"], sorted(set(u) - {u[j]}) + ["v", "w0"]):
            change(common + list(pair))
        change(["v", u[j], *triple])
    assert len(edges) == 4 * n * (n + 3) * (len(u) + 1) + len(triples)

    balanced = dict.fromkeys(a + b, F(1, n))
    balanced.update(dict.fromkeys(colors, F(1, 4 * n)))
    balanced["c"] = 1 - F(1, n)
    balanced.update(dict.fromkeys(u, F(1, 2 * len(u))))
    balanced.update(v=F(1, 2), w0=balanced[u[0]], w1=1 - balanced[u[0]])
    core = a + ["c"] + b + colors
    skew = {k: F(6 * i, len(core) * (len(core) + 1)) for i, k in enumerate(core, 1)}

    def evaluate(w):
        assert sum(w.values()) == 5
        value = sum(prod(w[k] for k in e) for e in edges)
        A, B, D, U = (sum(w[k] for k in group) for group in (a, b, colors, u))
        q = U + w["v"]
        x, s = q - 1, U / q if q else 0
        ha, hb = (A + D - w["c"]) / 2, (B + D - w["c"]) / 2
        loss = s * (4 - A) * (A - 1) ** 2 / 4 + (1 - s) * (4 - B) * (B - 1) ** 2 / 4
        loss += sum(s * w[i] * (w[j] - hb) ** 2 for i, j in zip(a, b))
        loss += sum((1 - s) * w[i] * (w[j] - ha) ** 2 for i, j in zip(b, a[1:] + a[:1]))
        h = [w[a[j]] * w[b[(j + 1) % n]] * w["c"] for j in range(len(u))]
        penalty = sum(t * (w["w1"] + w[k] - 1) ** 2 for t, k in zip(h, u))
        extra = w["v"] * sum(w[k] * prod(w[i] for i in e) for k, e in zip(u, triples))
        assert value == 1 - (1 - x**2) * loss - x**2 * (1 - sum(h)) - penalty + extra
        return value

    assert evaluate(balanced) == 1 + F(3, 4) ** 3 / (108 * n**3)
    for q in (F(0), F(1, 3), F(5, 4), F(2)):
        skew.update({k: q * (j + 1) / 10 for j, k in enumerate(u + ["v"])})
        skew.update(w0=(2 - q) / 3, w1=(2 - q) * 2 / 3)
        value = evaluate(skew)
        if q in (0, 2):
            assert value <= 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable exact checks.")
    constants()
    for size in (3, 4, 11):
        example(size)
    print("Scalar margins, coefficient box, pair exchanges and 15 exact edge evaluations passed.")
