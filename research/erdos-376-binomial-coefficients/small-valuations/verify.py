"""Finite estimates for Graham's problem. Requires python-flint==0.9.0."""

from itertools import product
from math import factorial
from pathlib import Path

from flint import acb, acb_mat, arb, ctx


def seven():
    m = 256
    rows = []
    for i in range(m):
        row = []
        for q in range(7):
            v = arb(2 * (i + q * m) + 1) / (14 * m)
            f = abs(2 * (3 * v).cos_pi() + 3 * v.cos_pi()) / 5
            row.append(((i + q * m) // 7, (f + 9 * arb.pi() / (70 * m)) / 7))
        rows.append(row)

    def apply(w):
        return [sum(a * w[j] for j, a in row) for row in rows]

    w = [arb(1)] * m
    for _ in range(6):
        w = apply(w)
    bound = arb(0)
    for f, g in zip(w, apply(w)):
        assert f > 0
        bound = bound.max(g / f)
    print("7 transfer ratio", bound.str(12), flush=True)
    assert bound**2 * 7 < 1
    assert 10**1000 > 3**1000 * 7**618


def diagonal(a, b):
    return acb_mat([[a, 0], [0, b]])


def direct(p, prob, fourier):
    size = p**3
    offset = arb(1) / 7
    words = []
    for x in range(size):
        a = x
        for b in (0, 1):
            inc, weight = b, arb(1)
            for j in range(3):
                digit = (a // p**j) % p
                weight *= prob[inc][digit]
                inc = int(digit + inc > p // 2)
            words.append((x, b, inc, (weight / size).sqrt()))
    for k in range(-(size // 2), size // 2 + 1):
        test = acb_mat(2, 2)
        for x, b, s, w in words:
            sn, cs = (-2 * (k + offset) * x / size).sin_cos_pi()
            test[s, b] += w * acb(cs, sn)
        a = diagonal(1, 1)
        u, n = offset, k
        for _ in range(3):
            label = (n + p // 2) % p - p // 2
            u, n = (u + label) / p, (n - label) // p
            a = a * fourier(u)
        for i, j in product(range(2), repeat=2):
            assert (a[i, j] - test[i, j]).contains(0)


def entropy(p, rows, length, centre, cap):
    assert all(len(row) == p and sum(row) == 10**6 and min(row) > 0 for row in rows)
    prob = [[arb(w) / 10**6 for w in row] for row in rows]
    q0, q1 = [sum(row[p // 2 + 1 - b:]) for b, row in enumerate(prob)]
    mu = q0 / (1 + q0 - q1)
    assert arb(1) / 6 < mu < arb(1798) / 10000
    assert abs(q1 - q0) < arb(1) / 2
    d = diagonal(1 - mu, mu)

    def fourier(u):
        a = acb_mat(2, 2)
        for x in range(p):
            sn, cs = (-2 * x * u).sin_cos_pi()
            for b in (0, 1):
                a[int(x + b > p // 2), b] += (prob[b][x] / p).sqrt() * acb(cs, sn)
        return a

    direct(p, prob, fourier)
    code = (Path(__file__).parent / f"code{p}.txt").read_text().splitlines()
    assert len(code) == p**(length - 1)
    costs = []
    for line in code:
        w = list(map(int, line.split()))
        assert len(w) == p and min(w) > 0
        costs.append([(arb(sum(w)) / x).log() / arb(p).log() for x in w])
    assert all(0 < c < 8 for row in costs for c in row)

    def step(a, f):
        return a * f * a.conjugate().transpose()

    def local(u, i=0, j=0):
        f = acb_mat(2, 2)
        for q in range(p):
            v = (u + q - p // 2) / p
            value = d * costs[j][q] if i + 1 == length else local(v, i + 1, j + q * p**i)
            f += step(fourier(v), value)
        return f

    # Same interpolation as in the two-factor entropy calculation for #400.
    m, steps = 32, 16
    angles = [arb(2 * i + 1) / (2 * m) for i in range(m)]
    grid = [a.cos_pi() / 2 for a in angles]
    cosines = [[(a * k).cos_pi() for k in range(1, m)] for a in angles]

    def cardinal(v):
        terms = [arb(1), 2 * v]
        for _ in range(2, m):
            terms.append(4 * v * terms[-1] - terms[-2])
        return [(1 + 2 * sum(a * b for a, b in zip(terms[1:], row))) / m
                for row in cosines]

    data = []
    for u in grid:
        node = []
        for q in range(p):
            v = (u + q - p // 2) / p
            node.append((fourier(v), cardinal(v)))
        data.append(node)

    def apply(values, node):
        f = acb_mat(2, 2)
        for a, row in node:
            f += step(a, sum((c * x for c, x in zip(row, values)), acb_mat(2, 2)))
        return f

    values = [local(u) for u in grid]
    for _ in range(steps):
        values = [apply(values, node) for node in data]
    worst = arb(0)
    for f in values:
        for i, j in product(range(2), repeat=2):
            worst = worst.max(abs(f[i, j] - d[i, j] * centre / 10**6))
    remainder = 16 * (arb.pi() / 2)**m / factorial(m)
    error = remainder * sum(8**j for j in range(steps + 1))
    assert error < arb(1) / 10**10
    bound = arb(centre) / 10**6 + 8 * 2 * 6 * worst + error
    print(p, "carry", mu.str(10), "node error", worst.str(10),
          "entropy upper bound", bound.str(12), flush=True)
    assert bound < arb(cap) / 10000


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    ctx.prec = 240
    seven()
    entropy(3, [[434334, 434334, 131332],
                [599304, 200348, 200348]], 4, 267816, 2682)
    entropy(5, [[254741, 338679, 254741, 75920, 75919],
                [346440, 346445, 115842, 75431, 115842]], 3, 229242, 2297)
