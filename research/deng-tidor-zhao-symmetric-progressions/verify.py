"""Exact finite checks accompanying the uniform progression bound."""

from itertools import combinations, product
from math import lcm, prod


def weights(a):
    denominators = [prod(x - y for y in a if x != y) for x in a]
    scale = lcm(*denominators)
    return scale, [scale // d for d in denominators]


def interpolation_checks():
    count = 0
    for k in (4, 6, 8, 10):
        for nodes in combinations(range(13), k):
            scale, w = weights(nodes)
            assert all(sum(w[:t]) for t in range(1, k))
            for j in range(k):
                moment = sum(c * x**j for c, x in zip(w, nodes))
                assert moment == (scale if j == k - 1 else 0)
            count += 1
    print(f"{count} node sets: all interpolation moments and proper prefix sums checked")


def norm(x):
    # Matrix columns are x, T*x and T^2*x in F_5[T]/(T^3+T+1).
    a, b, c = x
    d, e, f = -c, a - c, b
    g, h, i = -f, d - f, e
    return (a * (e*i - f*h) - d * (b*i - c*h) + g * (b*f - c*e)) % 5


def cubic_checks():
    assert all((i**3 + i + 1) % 5 for i in range(5))
    values = {x: norm(x) for x in product(range(5), repeat=3)}
    assert [x for x in values if values[x] == 0] == [(0, 0, 0)]
    for x, h in product(values, repeat=2):
        y = [values[tuple((a + i*b) % 5 for a, b in zip(x, h))] for i in range(4)]
        assert (-y[0] + 3*y[1] - 3*y[2] + y[3] - 6*values[h]) % 5 == 0
    print(f"{len(values)**2} base point and step pairs: cubic identity checked")


def label(a):
    # Evaluate at the left endpoint a/500. Each digit and guard is constant
    # on the entire half-open cell, including this endpoint.
    v = tuple((a * 5**j // 500) % 5 for j in (1, 2, 3))
    bins = [(4 * a * 5**j // 500) % 4 for j in (1, 2, 3)]
    return bins[0] + 13*bins[1] + 169*bins[2] + 13**3 * norm(v)


def torus_checks():
    modulus = 5 * 13**3
    labels = [label(a) for a in range(500)]
    assert min(labels) >= 0 and max(labels) < modulus
    hits = 0
    for a, b in product(range(500), repeat=2):
        for e, f, g in product((0, 1), repeat=3):
            j = (a + b + e) % 500
            k = (j + b + f) % 500
            l = (k + b + g) % 500
            if (-labels[a] + 3*labels[j] - 3*labels[k] + labels[l]) % modulus == 0:
                assert a // 4 == j // 4 == k // 4 == l // 4
                hits += 1
    assert hits >= 500  # in particular, the zero steps
    print(f"2000000 cell and carry cases: {hits} zero differences, all in one digit cell")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    interpolation_checks()
    cubic_checks()
    torus_checks()
