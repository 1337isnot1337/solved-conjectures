"""Independent rational checks for the degree 81 proof. Run without -O."""

from fractions import Fraction as F
from math import comb, factorial, ceil

X, Y, L, rho, factor = F(10160, 10**7), F(2265, 10**7), F(26, 25), F(9, 10), F(166, 5)
P = 1 / (1 - X)
Q = 1 + Y * P

# Width endpoints, three payments, and two nontrivial splits.
PLANS = [
    (0, 10, 20060, 81710, 117120, 14, 40),
    (11, 19, 20430, 78780, 130770, 0, 22),
    (20, 29, 20720, 76690, 146780, 0, 4),
    (30, 79, 25800, 68780, 179870, 0, 0),
]


def layer(n, j):
    return comb(n, j) * 2 ** (n - j)


def levels(n, j):
    return sum(layer(n, i) for i in range(j + 1))


def shift(n, r):
    """Closed formula using lower tails, with the recurrence checked separately."""
    g = [F(0)] + [F(levels(n, j), (n - j) * layer(n, j)) for j in range(r)]
    assert min(g) == 0 and max(g) == g[r]
    assert all((n - j) * g[j + 1] == 1 + 2 * j * g[j] for j in range(r))
    assert all(factorial(80 if n == 80 else 65) % a.denominator == 0 for a in g)
    return g


def plan(lo, hi, a, b, c, u, v):
    # Work backwards from 15 marks to zero. Variable d counts marks used.
    value = [c] * 65
    cost = c
    for d in reversed(range(15)):
        n = 79 - d
        paid = {0: a, 5: b}.get(d, 0)

        def split(j):
            if j + d < 37:
                return 0
            if j + d == 37:
                return u
            if j + d == 38:
                return v
            return 1000

        miss = [z * split(j) // 1000 for j, z in enumerate(value)]
        hit = [3 * z - 2 * m for z, m in zip(value, miss)]
        assert all(0 <= m <= z for z, m in zip(value, miss))
        assert all(h + 2 * m == 3 * z for h, m, z in zip(hit, miss, value))

        # Append boundary entries, which have multiplicity zero.
        hit.insert(0, 0)
        miss.append(0)
        value = [
            paid + (j * hit[j] + max(0, n - j - hi) * miss[j]) // n
            for j in range(n + 1)
        ]
        upcoming = paid + ceil(L * (1 - F(max(lo - d, 0), 790)) * cost)
        for w in range(max(0, lo - d), min(hi, n) + 1):
            assert n * upcoming >= n * paid + L * (n - w + w * rho) * cost
            for j in range(n + 1):
                # A hit earns hit[j], and at least n-j-w misses are usable.
                assert n * (value[j] - paid) <= j * hit[j] + max(0, n - j - w) * miss[j]
        cost = upcoming
    assert cost <= 10000 * factor
    g = shift(80, 40)
    weakest_ratio, level = min((F(value[j], 800000) / g[j + 1], j) for j in range(40))
    assert weakest_ratio >= 1
    print("width", lo, "through", hi, "cost in 1e-4", cost,
          "minimum coverage ratio in 1e-6 rounded down", int(10**6 * weakest_ratio),
          "at j =", level)


def verify():
    assert 0 < Y < X < 1
    assert P**2 * Q**164 <= L
    print("P^2 Q^164 in 1e-12 rounded up", ceil(10**12 * P**2 * Q**164))
    assert [w for lo, hi, *_ in PLANS for w in range(lo, hi + 1)] == list(range(80))
    for args in PLANS:
        plan(*args)

    weights = [F(0)] * 40
    for m in range(40, 80):
        n = m - 17
        H = shift(n, 23)[-1]
        required = F(layer(m, 40), 9 * levels(m, 40)) * L**19 * (1 + n * H * (L - 1))
        weights.append(F(int(10**7 * required) + 1, 10**7))
    weights.append(Y)
    assert len(weights) == 81
    for m in range(81):
        assert weights[m] <= Y * rho ** (80 - m)
        assert sum(weights[:m + 1]) <= X * rho ** (80 - m)
    assert sum(weights) == F(10133, 10**7)
    print("w_40 through w_80 in 1e-7")
    print(*(int(10**7 * w) for w in weights[40:]))
    print("sum in 1e-7", int(10**7 * sum(weights)), "against", int(10**7 * X))
    basic = F(layer(80, 40), 9 * levels(80, 40)) * L**2
    charge = (2 * X + 164 * Y) * L * P
    permitted = (Y / basic - 1) / charge
    required = basic * (1 + factor * charge)
    assert factor < permitted
    assert required < Y
    print("permitted coefficient in 1e-6 rounded down", int(permitted * 10**6))
    print("required last bound in 1e-12 rounded up", ceil(required * 10**12),
          "against", int(10**12 * Y))
    print("PASS degree 81")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    verify()
