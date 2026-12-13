"""Exact checks for all-degrees.md, including its finite scalar test."""

from fractions import Fraction as F
from math import comb


def mass(a, j):
    if j < 0:
        return 0
    if not a:
        return int(j == 0)
    return comb(2 * a + j - 1, j)


def variance(a, j, i):
    """Variance divided by squared mean for the count of parts equal to i."""
    total = mass(a, j)
    first = a * (i + 1) * mass(a - 1, j - i)
    second = a * (a - 1) * (i + 1) ** 2 * mass(a - 2, j - 2 * i)
    return F(total * (first + second), first**2) - 1


def scalar_test():
    cases = [
        (3, 35, F(6894377, 8631360)),
        (4, 76, F(115, 432)),
        (5, 95, F(539, 3200)),
        (6, 114, F(29, 250)),
    ]
    for p, limit, expected in cases:
        a = p - 1
        gamma = F(p, 3 * (2 * p - 1))
        h, q = F(1), F(0)
        values = []
        for j in range(limit):
            d, e = p + j, p - 2 + j
            weight = p * mass(a, j)
            next_weight = p * mass(a, j + 1)
            assert h == sum(
                (-1) ** k * comb(2, k) * koebe(p, j - k)
                for k in range(min(j, 2) + 1)
            )
            assert d * h * (1 - q) == weight
            multiplier = 2 * e * h / (d + e) ** 2
            next_h = (next_weight + e * h) / (d + 1)
            next_q = e * h / ((d + 1) * next_h)
            value = multiplier * (
                (1 / gamma + 2 * variance(a, j, 0) + 2 * q) / weight
                + (2 * variance(a, j + 1, 1) + 2 / next_q) / next_weight
            )
            assert 0 <= value < 1, (p, j, value)
            values.append(value)
            h, q = next_h, next_q
        assert max(values) == expected
        print(f"p = {p}, checked {limit} indices, maximum {max(values)}")


def koebe(p, j):
    return F(p * comb(2 * p + j, j), p + j)


def compositions(a, j):
    if a == 1:
        yield (j,)
        return
    for i in range(j + 1):
        for rest in compositions(a - 1, j - i):
            yield (i,) + rest


def moments():
    """Check both moment formulas and the change of distinguished slot."""
    count = 0
    for a in range(2, 7):
        for j in range(10):
            adjusted = []
            for i in (0, 1):
                total = first = second = product = 0
                for parts in compositions(a, j + i):
                    w = y = 1
                    for k in parts:
                        w *= k + 1
                        y *= 1 - k * 3
                    n = parts.count(i)
                    total += w
                    first += w * n
                    second += w * n * n
                    product += w * n * y
                assert total == mass(a, j + i)
                assert variance(a, j + i, i) == F(total * second, first**2) - 1
                adjusted.append(F(product, first))
                count += 1
            assert adjusted[1] == -2 * adjusted[0]
    print(f"Checked {count} count variances and {count // 2} reweightings")


# Truncated series operations for a separate formal check of the evolution.
N = 13
ZERO = (F(0),) * (N + 1)
ONE = (F(1),) + ZERO[1:]


def add(u, v, factor=1):
    return tuple(x + factor * y for x, y in zip(u, v))


def mul(u, v):
    return tuple(sum(u[i] * v[j - i] for i in range(j + 1)) for j in range(N + 1))


def times(k, u):
    return tuple(k * x for x in u)


def euler(u):
    return tuple(j * x for j, x in enumerate(u))


def evolve(f, direction):
    """Build the inverse and log generating series and their time derivatives."""
    kernel = tuple(F((-direction) ** j) for j in range(N + 1))
    driving = add(times(2, kernel), ONE, -1)
    dot_f = add(f, mul(driving, euler(f)), -1)
    powers = [ONE]
    derivatives = [ZERO]
    for _ in range(N):
        derivatives.append(add(mul(derivatives[-1], f), mul(powers[-1], dot_f)))
        powers.append(mul(powers[-1], f))
    # The local inverse g is determined by g(f) = z.
    inverse = [F(0), F(1)]
    dot_g = [F(0), F(0)]
    for j in range(2, N + 1):
        inverse.append(-sum(inverse[k] * powers[k][j] for k in range(1, j)))
        dot_g.append(-sum(
            dot_g[k] * powers[k][j] + inverse[k] * derivatives[k][j]
            for k in range(1, j)
        ))
    H = tuple((-1) ** (k + 1) * x for k, x in enumerate(inverse))
    HP = [ONE]
    G, log_g = [ONE], [ZERO]
    dot_G, dot_log = [ZERO], [ZERO]
    checks = 0
    for p in range(1, N):
        HP.append(mul(HP[-1], H))
        # (1+u) G = 1 + H(uf)/z
        Hdot = (-1) ** (p + 1) * dot_g[p]
        value = times(H[p], powers[p])
        tangent = add(times(Hdot, powers[p]), derivatives[p], H[p])
        G.append(add(value[1:] + (F(0),), G[-1], -1))
        dot_G.append(add(tangent[1:] + (F(0),), dot_G[-1], -1))
        L, Ldot = G[p], dot_G[p]
        for i in range(1, p):
            L = add(L, mul(log_g[i], G[p - i]), -F(i, p))
            Ldot = add(Ldot, mul(dot_log[i], G[p - i]), -1)
        log_g.append(L)
        dot_log.append(Ldot)
        source = 2 * sum(direction**k * HP[k][p] for k in range(1, p + 1))
        lhs = add(Ldot, mul(driving, euler(L)))
        rhs = times(source, mul(powers[p], kernel))
        # Division by z above costs the last coefficient.
        assert lhs[:N] == rhs[:N]
        assert not any(L[:p])
        if f[2] == 2 and direction == 1:
            for j in range(N - p):
                assert F(p, comb(2 * p, p)) * L[p + j] == koebe(p, j)
        checks += N - p
    return checks


def formal_checks():
    functions = [
        tuple(F(i) for i in range(N + 1)),
        (F(0), F(1)) + tuple(F((-1) ** i, i + 1) for i in range(2, N + 1)),
        (F(0), F(1)) + tuple(F(i % 5 - 2) for i in range(2, N + 1)),
    ]
    checks = sum(evolve(f, lam) for f in functions for lam in (1, -1))
    print(f"Checked {checks} logarithmic evolution coefficients")


def kernel_values(s, p, m, b):
    """Compute (9) and its derivative from the inverse Koebe coefficients."""
    n = p + m
    weight = lambda i: 1 if b == 1 else i + 1
    tau, dtau = [], []
    for j in range(m + 2):
        z = [F(0), F(0)]
        for k in range(p + j, n + 1):
            # Coefficient of v^k in v^(p+j) / ((1+v)(1-v)^(2b))
            index = k - p - j
            mult = index // 2 + 1 if b == 1 else (-1) ** index
            for l in range(k, n + 1):
                factor = F(k, l) * (-1) ** (l - k) * comb(2 * l, l - k)
                entry = factor * mult * s**l
                for r in range(l, n + 1):
                    if b and r != n:
                        continue
                    w = weight(n - r) * mass(l, r - l)
                    z[0] += entry * w
                    z[1] += l * entry * w
        tau.append(z[0])
        dtau.append(z[1])
    for j in range(m + 1):
        assert tau[j] >= tau[j + 1] >= 0
        assert dtau[j] + dtau[j + 1] == (
            (p + j) * tau[j] - (p + j - 2 * b) * tau[j + 1]
        )
        if s == 1:
            assert tau[j] + tau[j + 1] == m - j + 1
    return tau, dtau


def balance(p, m, b, s, direction):
    """Compare (11) with the evolution in (7) on rational test states."""
    tau, dtau = kernel_values(s, p, m, b)
    h = r = dr = F(0)
    lhs = rhs = 0
    for j in range(m + 1):
        d = p + j
        e = d - 2 * b
        weight = p * mass(p - b, j)
        control = F((j + p) % 5 - 2, 2)
        next_h = (weight + (e - 1) * h) / d
        next_r = F((p * j + 1) % 7 - 3, 4)
        next_dr = (
            weight * control + direction * h * ((e - 1) * r - dr)
        ) / next_h - d * next_r
        h, r, dr = next_h, next_r, next_dr
        z = dr / d
        q = 1 - weight / (d * h)
        penalty = (r + z - control) ** 2 / q if j else 0
        lhs += h * (
            (dtau[j] + dtau[j + 1]) * (1 - r**2)
            - 2 * (tau[j] + tau[j + 1]) * r * dr
        )
        rhs += weight * tau[j] * (1 - control**2 + penalty)
        rhs += d * h * (tau[j] - d * tau[j + 1] / e) * z**2
    assert lhs == rhs


def energy_checks():
    count = 0
    for p in (1, 2, 3, 4, 7):
        for b in range(1 + int(p >= 3)):
            for s in (F(1, 7), F(1, 2), F(4, 5), F(1)):
                for direction in (-1, 1):
                    balance(p, 7, b, s, direction)
                    count += 1
    print(f"Checked {count} rational energy identities")



if __name__ == "__main__":
    scalar_test()
    moments()
    formal_checks()
    energy_checks()
