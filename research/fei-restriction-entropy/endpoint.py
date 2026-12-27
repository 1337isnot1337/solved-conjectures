"""Test the limiting-exponent bound and its modified singleton transport."""

from itertools import product
from math import e, exp, log, log1p
from random import Random

from check import entropy_term as h, walsh
from selection import close, cost, restrict_pair, upper


def influences(a):
    return [sum(x * x for s, x in enumerate(a) if s & (1 << i))
            for i in range(len(a).bit_length() - 1)]


def value(a, q, pivots):
    result = 0.0
    for s, x in enumerate(q):
        if not x:
            continue
        k = s.bit_count()
        if k == 1:
            result += 2 * x * log(pivots[s.bit_length() - 1] / x)
        else:
            result += h(x) - (2 * k - 1) * x * log(x / (a[s] * a[s]))
    return result


def check_state(a, q, depth):
    p = influences(a)
    n = len(p)
    loss = (n - 1) * value(a, q, p)
    b = sum(q)
    r = sum(x for s, x in enumerate(q) if s.bit_count() >= 2)
    cap = r * (21 + 4 * log(b / r)) if r else 0
    cap += sum(s.bit_count() * cost(2, s.bit_count() - 1) * x
               for s, x in enumerate(q) if s.bit_count() >= 3)
    nodes = 1
    for i in range(n):
        bit = 1 << i
        # Only use the power transport for outputs of size at least two.
        # Zero out singleton inputs, which can be off the Walsh support.
        trimmed = [x if s.bit_count() >= 2 else 0.0 for s, x in enumerate(q)]
        children = restrict_pair(a, trimmed, i, 2)
        rows = []
        for v, u in children:
            newp = influences(v)
            for j in range(n - 1):
                old = j + (j >= i)
                mask = 1 << old
                mass = q[mask] + q[mask + bit]
                u[1 << j] = mass * newp[j] / p[old] if p[old] else 0
            loss -= 0.5 * value(v, u, newp)
            rows.append(u)
            if depth and n > 1:
                nodes += check_state(v, u, depth - 1)
        for s in range(1, len(a) // 2):
            old = s + (s // bit) * bit
            close((rows[0][s] + rows[1][s]) / 2, q[old] + q[old + bit])
    upper(loss, cap)
    return nodes


def verify(f, rng, depth):
    a = [x / len(f) for x in walsh(f)]
    p = influences(a)
    n = len(p)
    I = sum(p)
    D = [sum(a[(1 << i) + (1 << j)] ** 2 for j in range(n) if j != i)
         for i in range(n)]
    upper(sum(d**3 / t**4 for d, t in zip(D, p) if t), 2**23)
    d = rng.randint(1, n)
    weights = [0.0] * len(f)
    m = entropy = moment = 0.0
    for s, x in enumerate(a):
        if not s:
            continue
        k = s.bit_count()
        y = x*x
        if k <= d and rng.randrange(3):
            m += k * y
            entropy += h(y)
        moment += y ** (1 - 1 / (2*k)) / (1 + log(k))**4
        reference = p[s.bit_length() - 1] if k == 1 else y
        if depth >= 0 and rng.randrange(5):
            weights[s] = reference * 10 ** rng.uniform(-3, 3)
    if m:
        upper(entropy, m * (2 * log(d) + 2 * log(I / m) + 28))
    upper(moment, exp(11 + 2 / e) * I)
    return check_state(a, weights, depth) if depth >= 0 else 0


def main():
    cases = nodes = 0
    rng = Random(238921)
    for n in range(1, 10):
        if n <= 4:
            tests = product((-1, 1), repeat=1 << n)
        else:
            tests = ([rng.choice((-1, 1)) for _ in range(1 << n)] for _ in range(25))
        for f in tests:
            depth = n - 1 if n <= 3 else -1
            if n == 4 and cases % 1024 == 0:
                depth = 1
            elif n >= 5 and cases % 4 == 0:
                depth = 0
            nodes += verify(f, rng, depth)
            cases += 1
    print(f"{cases} function checks, {nodes} transported states")


if __name__ == "__main__":
    main()
