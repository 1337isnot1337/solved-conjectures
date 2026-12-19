"""Rational cross-checks for the four-uniform non-jump proof. No dependencies."""

from fractions import Fraction as Q
from itertools import product


def edges(n, successors):
    """Use integer pair indices and strings for the five special vertices."""
    a = [("a", i) for i in range(n)]
    b = [("b", i) for i in range(n)]
    out = [frozenset("uvxy")]
    for i in range(n):
        for r, t in product([b[i], "c", "x"], [w for w in b if w != b[i]] + ["y"]):
            if (r, t) != ("x", "y"):
                out.append(frozenset(("u", a[i], r, t)))
        front = [a[j] for j in successors[i]]
        for r, t in product(["c"] + front, [w for w in a if w not in front] + ["x", "y"]):
            out.append(frozenset(("v", b[i], r, t)))
    assert all(len(e) == 4 for e in out) and len(set(out)) == len(out)
    assert all(len(e & out[0]) <= 2 and len(e & set("uv")) == 1 for e in out[1:])
    return set(out)


def evaluate(n, successors, graph, a, b, c, x, y, u, v):
    weights = {"c": c, "x": x, "y": y, "u": u, "v": v}
    weights.update({("a", i): a[i] for i in range(n)})
    weights.update({("b", i): b[i] for i in range(n)})
    assert min(weights.values()) >= 0 and sum(weights.values()) == 4
    A, B, d = sum(a), sum(b), x + y
    assert A + B + c + d == 3
    h, k = 1 - A, B - 1
    alpha, beta = d - h, y - h / 2
    t = [sum(a[j] for j in row) for row in successors]
    loss1 = (3 + h) * h**2 / 4 + sum(a[i] * (b[i] - beta - k)**2 for i in range(n))
    loss2 = (3 - k) * k**2 / 4 + sum(b[i] * (t[i] - alpha - k / 2)**2 for i in range(n))
    value = Q(0)
    for e in graph:
        term = Q(1)
        for vertex in e:
            term *= weights[vertex]
        value += term
    assert value == u * (1 - loss1 - A * x * y) + v * (1 - loss2) + u * v * x * y
    return value


def check(n):
    rows = [{(i + 1) % n, (i + 2) % n} for i in range(n)]
    graph = edges(n, rows)
    h = Q(1, 2 * n**2)
    a, b = [(1 - h) / n] * n, [Q(1, n)] * n
    x, y = Q(1, n) + h * (Q(1, 2) - Q(2, n)), Q(1, n) + h / 2
    value = evaluate(n, rows, graph, a, b, 1 - 2 * a[0], x, y, h / 4, 1 - h / 4)
    assert value - 1 >= Q(1, 64 * n**6)
    z = [i + 1 for i in range(2 * n + 3)]
    scaled = [Q(3 * item, sum(z)) for item in z]
    for other in (rows, [set(range(i + 1, n, 2)) for i in range(n)]):
        evaluate(n, other, edges(n, other), scaled[:n], scaled[n:2*n],
                 *scaled[-3:], Q(2, 7), Q(5, 7))

    # Cut at each cyclic rotation and compare the actual induced edge set.
    forward = [set(range(i + 1, min(i + 3, n - 2))) for i in range(n - 2)]
    ordered = edges(n - 2, forward)
    for start in range(n):
        image = {w: w for w in "uvcxy"}
        image.update({(letter, i): (letter, (start + i) % n)
                      for letter in "ab" for i in range(n - 2)})
        remaining = set(image.values())
        assert {e for e in graph if e <= remaining} == {
            frozenset(image[w] for w in e) for e in ordered}


def margins():
    z = Q(9, 100)
    t = Q(9, 8)
    assert ((1 + z) / 2)**4 < z and (1 + z) / (1 - z / 3) < t
    assert (t + 14 + 81 / t) / 256 > Q(1, 3)
    m = t**2 / 4
    assert 1 - 3 * m / 4 >= Q(3, 4) and 4 * m / 9 == Q(9, 64) < Q(1, 7)
    assert 4 * m**2 / (3 * 6) < Q(1, 6)**2
    assert Q(6, 7) * (3 - Q(1, 6)) / 4 >= Q(1, 3) + Q(1, 4)
    assert 4 * (1 + z)**2 / (3 - z) < Q(7, 4) and Q(7, 4) * t**4 < 3
    d = 1 + 3 * Q(4, 9) * Q(1, 4)**2
    assert d == Q(13, 12) and d**2 <= Q(6, 5) and Q(3, 4) + 3 * d**3 <= 5
    assert Q(8, 9) * Q(27, 256) <= Q(1, 6)
    assert -Q(3, 4) - Q(11, 4)**2 / (4 * Q(51, 16)) >= -Q(11, 8)
    assert Q(7, 48) - Q(11, 8)**2 / 15 == Q(19, 960) > 0


if __name__ == "__main__":
    margins()
    for size in (4, 5, 6, 8, 11, 17):
        check(size)
    print("Scalar margins, edge sets, square identities, cycle gains and all 51 cuts passed.")
