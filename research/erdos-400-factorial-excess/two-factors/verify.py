"""Verify the three finite inequalities used in the two-factor proof.

Requires python-flint 0.9.0. All comparisons use integers or Arb balls.
"""

from itertools import product
from math import factorial
from pathlib import Path

from flint import acb, acb_mat, arb, ctx


def binary():
    # Upper step functions on the closed cells [i/m,(i+1)/m].
    m, depth = 128, 12
    cosine = [(arb(i) / (2 * m)).cos_pi() for i in range(m)]

    def visit(values, levels):
        if levels == 0:
            bound = arb(0)
            for v in values:
                bound = bound.max(v)
            return bound.log() / arb(2).log()
        left = [values[i // 2] for i in range(m)]
        right = left[::-1]  # All the upper step functions are symmetric.
        fixed = [(a + b) / 2 for a, b in zip(left, right)]
        free = [(a * c + b * d) / 2 for a, b, c, d in
                zip(left, right, cosine, reversed(cosine))]
        return (visit(fixed, levels - 1) + visit(free, levels - 1)) / 2

    rate = -visit([arb(1)] * m, depth) / depth
    assert rate > arb(334) / 1000
    print("binary rate lower bound", rate.str(14), flush=True)


def diagonal(v):
    return acb_mat([[v[0], 0], [0, v[1]]])


def compressed(a, w):
    return a * w * a.conjugate().transpose()


def cross_check_channel(p, r, fourier):
    # Small direct DFTs, including a nonzero incoming frequency offset, to
    # check orientation, phase, carry boundaries and balanced label order.
    n = 3 if p == 3 else 2
    size = p**n
    u = arb(1) / 7
    step = arb(2) / size
    phases = []
    for k in range(-(size // 2), size // 2 + 1):
        row = []
        for x in range(size):
            sn, cs = (-step * (k + u) * x).sin_cos_pi()
            row.append(acb(cs, sn))
        phases.append(row)
    tested = 0
    for target in range(size):
        d = [(target // p**j) % p for j in reversed(range(n))]
        words = []
        for x in range(size):
            columns = []
            for b in (0, 1):
                prob = arb(1)
                for j, digit in enumerate(d):
                    power = p**(n - j - 1)
                    lower = int(x % power + b > target % power)
                    m = p - 1 - digit + lower
                    full = p * power
                    if x % full + b > target % full:
                        prob *= r[m] / m
                    else:
                        prob *= (1 - r[m]) / (p - m)
                columns.append((prob / size).sqrt())
            words.append(columns)
        for i, row in enumerate(phases):
            v = u
            a = acb_mat([[1, 0], [0, 1]])
            for j, digit in enumerate(d):
                v = (v + i // p**j % p - p // 2) / p
                a = a * fourier(digit, v)
            for b in (0, 1):
                direct = sum(y * w[b] for y, w in zip(row, words))
                assert abs(direct - a[0, b] - a[1, b]) < arb(1) / 10**40
                tested += 1
    print("base", p, "direct transform comparisons", tested, flush=True)



def odd(p, numerators, history, future, centre):
    # r[m] is the probability of a carry when m digits give one.
    r = [arb(0), *(arb(x) / 10000 for x in numerators), arb(1)]
    assert len(r) == p + 1
    mu = sum(r[1:p]) / (p - 1)
    assert mu > arb(p).log() / (arb(2).log() * (p - 1))
    stationary = [1 - mu, mu]
    assert all(x > arb(1) / 5 for x in stationary)

    def move(d, h):
        one = sum(h[b] * r[p - 1 - d + b] for b in (0, 1))
        return [1 - one, one]

    # Columns of B are indexed by the incoming carry from below.
    def fourier(d, v):
        a = [[acb(0), acb(0)], [acb(0), acb(0)]]
        for x in range(p):
            sn, cs = (-2 * x * v).sin_cos_pi()
            for b in (0, 1):
                s = int(x + b > d)
                m = p - 1 - d + b
                prob = r[m] / m if s else (1 - r[m]) / (p - m)
                a[s][b] += acb(cs, sn) * (prob / p).sqrt()
        return acb_mat(a)

    cross_check_channel(p, r, fourier)

    # Average the diagonal loss over the future target digits. File order
    # is (d,q) for each history position, d now, then all future digits.
    weights = (Path(__file__).parent / f"code{p}.txt").read_text().splitlines()
    assert len(weights) == p ** (2 * history + 1 + future)
    rows = iter(weights)
    losses = {}
    for pre in product(range(p), repeat=2 * history + 1):
        loss = [[arb(0), arb(0)] for _ in range(p)]
        for tail in product(range(p), repeat=future):
            h = stationary
            for d in reversed(tail):
                h = move(d, h)
            entries = [int(x) for x in next(rows).split()]
            assert len(entries) == p and min(entries) > 0
            for q, w in enumerate(entries):
                cost = (arb(sum(entries)) / w).log() / arb(p).log()
                assert cost < 8
                for b in (0, 1):
                    loss[q][b] += cost * h[b] / p**future
        for q in range(p):
            losses[pre + (q,)] = diagonal(loss[q])

    def local(u, pre=()):
        if len(pre) == 2 * (history + 1):
            return losses[pre]
        out = acb_mat(2, 2)
        for d, q in product(range(p), repeat=2):
            v = (u + q - p // 2) / p
            out += compressed(fourier(d, v), local(v, pre + (d, q)))
        return out / p

    # Polynomial interpolation on the roots of the Chebyshev polynomial.
    size, steps = 32, 16
    angles = [arb(2 * i + 1) / (2 * size) for i in range(size)]
    grid = [a.cos_pi() / 2 for a in angles]
    cosines = [[(a * k).cos_pi() for k in range(1, size)] for a in angles]

    def cardinal(v):
        terms = [arb(1), 2 * v]
        for _ in range(2, size):
            terms.append(4 * v * terms[-1] - terms[-2])
        return [(1 + 2 * sum(a * b for a, b in zip(terms[1:], row))) / size
                for row in cosines]

    data = []
    for u in grid:
        nxt = []
        for q in range(p):
            v = (u + q - p // 2) / p
            nxt.append((cardinal(v), [fourier(d, v) for d in range(p)]))
        data.append(nxt)

    def transfer(values, node):
        out = acb_mat(2, 2)
        for row, matrices in node:
            f = sum((c * value for c, value in zip(row, values)), acb_mat(2, 2))
            for a in matrices:
                out += compressed(a, f)
        return out / p

    values = [local(u) for u in grid]
    for _ in range(steps):
        values = [transfer(values, node) for node in data]
    ref = diagonal(stationary) * (arb(centre) / 10**6)
    worst = arb(0)
    for v in values:
        for i, j in product(range(2), repeat=2):
            worst = worst.max(abs(v[i, j] - ref[i, j]))
    assert worst < arb(2) / 10**6

    # True interpolant remainder and propagation to the whole interval.
    remainder = 16 * (arb.pi() / 2)**size / factorial(size)
    accumulated = remainder * sum(8**j for j in range(steps + 1))
    assert accumulated < arb(1) / 10**10
    bound = arb(centre) / 10**6 + 8 * 2 * 5 * worst + accumulated
    assert bound < arb({3: 2988, 5: 324}[p]) / 10000
    print("base", p, "carry", mu.str(12), "node error", worst.str(10),
          "entropy upper bound", bound.str(13), flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    ctx.prec = 240
    binary()
    odd(3, [7140, 8714], 2, 2, 298510)
    odd(5, [2720, 5010, 6960, 8550], 1, 1, 32157)
