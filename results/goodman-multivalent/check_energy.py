"""Exact checks for all-degrees.md, including its finite scalar test."""

from fractions import Fraction as F
from math import comb


def mass(a, j):
    if j < 0:
        return 0
    if not a:
        return int(j == 0)
    return comb(2 * a + j - 1, j)


def scalar_test():
    # The row gives the degree, exclusive upper index and location and value
    # of the maximum of the corrected comparison (17).
    cases = [
        (3, 35, 0, F(95, 96)),
        (4, 76, 1, F(26813, 26880)),
        (5, 95, 1, F(259979, 315000)),
        (6, 114, 1, F(269987, 384912)),
        (7, 133, 1, F(716803, 1177176)),
        (8, 152, 1, F(17889, 33280)),
        (9, 171, 1, F(19309729, 40153320)),
    ]
    for p, limit, argmax, expected in cases:
        a = p - 1
        r = 2 * a - 1
        source = F(5, 2) if p == 3 else F(3 * (2 * p - 1), p)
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
            multiplier = 2 * d * e * h / (d + e) ** 2
            assert multiplier * F(d + e, e) ** 2 == d * h * (F(d, e) - 1)
            next_h = (next_weight + e * h) / (d + 1)
            next_q = e * h / ((d + 1) * next_h)
            if j == 0 and p in (3, 4):
                old_cost = F(3 * (2 * p - 1), p * weight) + 2 / (next_q * next_weight)
                assert multiplier * old_cost == {3: F(23, 16), 4: F(115, 108)}[p]
            tail = F(j**2, 3 * r * (2 * j + r))
            zero = F(r, j + 1) if j else F(0)
            left = F(5, 2) if j == 1 else F(2)
            right = F(5, 3) if j == 0 else F(2)
            if j:
                assert 1 / prev_right + 1 / left == 1
            prev_right = right
            value = multiplier * (
                (source * (1 + tail / 3) + left * q) / weight
                + (zero + right / next_q) / next_weight
            )
            assert 0 <= value < 1, (p, j, value)
            values.append(value)
            h, q = next_h, next_q
        assert max(values) == values[argmax] == expected
        print(f"p = {p}, checked {limit} indices, maximum {expected} at {argmax}")


def koebe(p, j):
    return F(p * comb(2 * p + j, j), p + j)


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


def shifts():
    """Test the shift identity and the two squared error bounds on rational series."""
    count = 0
    for c in (tuple(F((-1)**j) for j in range(N + 1)),
              tuple(F(1, j + 1) for j in range(N + 1)),
              (F(1), F(0), F(4, 3)) + (F(0),) * (N - 2)):
        assert all(sum(x*x for x in c[:k]) <= k for k in range(1, N + 2))
        reciprocal = [F(1)]
        for k in range(1, N + 1):
            reciprocal.append(-sum(c[i] * reciprocal[k-i] for i in range(1, k + 1)))
        tail = (F(0), F(0)) + tuple(reciprocal[2:])
        power = ONE
        for r in range(1, 16):
            power = mul(power, c)
            if r < 3 or r % 2 == 0:
                continue
            full = mul(c, power)
            error = mul(tail, full)
            mass_r = [comb(r + i, i) for i in range(N + 1)]
            u = [x / y for x, y in zip(full, mass_r)]
            assert u[0] == 1 and u[1] == c[1]
            for j in range(N):
                b = mass_r[j]
                v = (power[j+1] - comb(r+j, j+1)*u[j+1]) / b
                assert u[j+1] - c[1]*u[j] == v - error[j+1]/b
                assert v*v <= F(r, j+1) * (1 - u[j+1]**2)
                budget = sum((2*k-1)*tail[k]**2 for k in range(2, j+2))
                assert (error[j+1]/b)**2 <= F(j**2, 3*r*(2*j+r)) * budget
                count += 1
    print(f"Checked {count} square-root shifts")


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
    shifts()
    formal_checks()
    energy_checks()
