"""Cross-check the restriction identities and the bounds in the accompanying note."""

from fractions import Fraction
from itertools import product
from math import comb, e, isclose, log, sqrt
from random import Random


def walsh(f):
    a = list(f)
    h = 1
    while h < len(a):
        for j in range(0, len(a), 2 * h):
            for i in range(j, j + h):
                x, y = a[i], a[i + h]
                a[i], a[i + h] = x + y, x - y
        h *= 2
    return a


def entropy_term(x):
    return -x * log(x) if x else 0.0


def require(condition, data):
    if not condition:
        raise AssertionError(data)


def close(a, b):
    require(isclose(a, b, rel_tol=2e-10, abs_tol=2e-10), (a, b))


def integral_check(n):
    # Expand the integrands in q = (p-c)/(1-c) and integrate monomials.
    for k in range(2, n + 1):
        total = Fraction()
        for j in range(2, k + 1):
            total += j * comb(k, j) * sum(
                Fraction((-1) ** t * comb(k - j, t), j - 1 + t)
                for t in range(k - j + 1)
            )
        require(total == k * sum(Fraction(1, t) for t in range(1, k)), k)
        for c in (Fraction(0), Fraction(2, 9), Fraction(1, 2), Fraction(1)):
            z = 1 - c
            value = sum(
                comb(k, j) * sum(
                    Fraction((-1) ** t * comb(k - j, t), j - 1 + t)
                    * (1 - c ** (j - 1 + t))
                    for t in range(k - j + 1)
                )
                for j in range(2, k + 1)
            )
            require(value == sum(z ** t for t in range(1, k)), (k, c))


def verify(f, z, restrictions):
    m = len(f)
    n = m.bit_length() - 1
    a = walsh(f)
    mu = [v * v / (m * m) for v in a]
    size = [s.bit_count() for s in range(m)]
    levels = [0.0] * (n + 1)
    ent = [0.0] * (n + 1)
    for k, v in zip(size, mu):
        levels[k] += v
        ent[k] += entropy_term(v)
    close(sum(levels), 1)
    influence = sum(k * v for k, v in enumerate(levels))
    close(influence, sum(
        sum(f[s] != f[s ^ (1 << i)] for s in range(m)) / m for i in range(n)
    ))
    if not influence:
        close(sum(ent), 0)
        return
    # The distance estimate is integral after scaling by the truth-table size.
    low = [a[s] ** 2 for s in range(m) if size[s] <= 1]
    require(8 * (sum(low) - max(low)) <= 45 * (m * m - sum(low)), (n, a))
    harmonic = [0.0] * (n + 1)
    for k in range(2, n + 1):
        harmonic[k] = harmonic[k - 1] + 1 / (k - 1)
    w = [z ** max(k - 1, 0) for k in range(n + 1)]
    phi = sum(u * v for u, v in zip(w, ent))
    b = sum(k * w[k] * v for k, v in enumerate(levels))
    t = sum(sum(z ** j for j in range(k)) * v for k, v in enumerate(levels))
    var = 1 - levels[0]
    cost = 2 * sum(k * w[k] * harmonic[k] * v for k, v in enumerate(levels))
    bound = min(t, 2 * (influence - b)) + (2 * b * log(influence / b) if b else 0)
    bound += (45 / 4) * (t - var) + cost
    require(phi <= bound + 2e-10, (f, z, phi, bound))
    for d in range(1, n + 1):
        truncated = sum(min(d, k) * v for k, v in enumerate(levels))
        cap = e * truncated * (17 + 2 * log(d * influence / truncated))
        require(sum(ent[:d + 1]) <= cap + 2e-10, (f, d))
    if not restrictions:
        return
    loss = erasure = js0 = js1 = 0.0
    for i in range(n):
        mask = 1 << i
        loss += phi
        for bit in (0, mask):
            child = [x for s, x in enumerate(f) if s & mask == bit]
            loss -= 0.5 * sum(
                w[s.bit_count()] * entropy_term((v / len(child)) ** 2)
                for s, v in enumerate(walsh(child))
            )
        for s in range(m):
            if s & mask:
                continue
            x, y = mu[s], mu[s + mask]
            j = size[s]
            erasure += w[j] * (entropy_term(x) + entropy_term(y) - entropy_term(x + y))
            deviation = entropy_term(x + y) - 0.5 * sum(
                entropy_term((sqrt(x) + sign * sqrt(y)) ** 2) for sign in (-1, 1)
            )
            require(-1e-12 <= deviation <= 2 * min(x, y) + 1e-12, (x, y))
            if j:
                js1 += w[j] * deviation
            else:
                js0 += deviation
    drift = sum(k * (w[k] - w[k - 1]) * ent[k] for k in range(1, n + 1))
    close(loss, erasure + js0 + js1 + drift)
    require(erasure <= sum(w[max(k - 1, 0)] * v for k, v in enumerate(ent)) + 2e-10, z)
    derivative = sum((k - 1) * z ** (k - 2) * ent[k] for k in range(2, n + 1))
    require(loss + (1 - z) * derivative <= phi + js0 + js1 + 2e-10, f)


def main():
    integral_check(32)
    rng = Random(2389)
    total = deep = 0
    for n in range(1, 5):
        for f in product((-1, 1), repeat=1 << n):
            full = n <= 3 or total % 127 == 0
            verify(f, (total % 17) / 16, full)
            total += 1
            deep += int(full)
    for n in (5, 6, 7, 8, 9):
        for j in range(36):
            f = [rng.choice((-1, 1)) for _ in range(1 << n)]
            for z in (0.0, (j + 1) / 37, 1.0):
                verify(f, z, True)
                total += 1
                deep += 1
    print(f"{total} sign/weight tests, {deep} selected for restriction checks, integrals through 32")


if __name__ == "__main__":
    main()
