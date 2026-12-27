"""Check the selection and moment inequalities, including order-dependent transport."""

from fractions import Fraction
from itertools import product
from math import comb, e, isclose, log, log1p
from random import Random

from check import entropy_term as h, require, walsh


def close(x, y):
    require(isclose(x, y, abs_tol=1e-8, rel_tol=1e-8), (x, y))


def upper(x, y):
    require(x <= y + 1e-8 * (1 + abs(x) + abs(y)), (x, y))


def cost(A, k):
    return (A * k - 1) * log1p(2 / (A * k - 2))


def exact_integrals(n):
    # Expand the polynomial in p against dp and log(1/p) dp, respectively.
    for k in range(2, n + 1):
        log_sum = Fraction()
        for j in range(2, k + 1):
            integral = Fraction()
            for t in range(k - j + 1):
                coefficient = comb(k, j) * comb(k - j, t) * (-1) ** t
                integral += Fraction(coefficient, j - 1 + t)
                log_sum += Fraction(coefficient, (j - 1 + t) ** 2)
            require(integral == Fraction(k, j * (j - 1)), (k, j))
        require(log_sum == k * sum(Fraction(1, j) for j in range(2, k + 1)), k)


def potential(a, q, A):
    return sum(h(z) - (A * s.bit_count() - 1) * z * log(z / a[s] ** 2)
               for s, z in enumerate(q) if z)


def restrict_pair(a, q, i, A):
    bit = 1 << i
    m = len(q) // 2
    weights = [[0.0] * m for _ in range(2)]
    coefficients = [[0.0] * m for _ in range(2)]
    for t in range(m):
        s = t + (t // bit) * bit
        x, y = a[s], a[s + bit]
        coefficients[0][t], coefficients[1][t] = x - y, x + y
        total = q[s] + q[s + bit]
        if t and total:
            k = t.bit_count()
            exponent = 2 - 2 / (A * k)
            l, r = abs(x - y) ** exponent, abs(x + y) ** exponent
            upper((x * x + (exponent - 1) * y * y) ** (exponent / 2), (l + r) / 2)
            weights[0][t] = 2 * total * l / (l + r)
            weights[1][t] = 2 * total * r / (l + r)
            close(sum(row[t] for row in weights), 2 * total)
    return list(zip(coefficients, weights))


def orders(a, q, A):
    # Enumerate every order and assignment, retaining distinct histories.
    n = len(a).bit_length() - 1
    layer = [(a, q)]
    history = {}
    drift = {}
    for j in range(n, 0, -1):
        history[j] = sum(potential(v, u, A) for v, u in layer) / len(layer)
        for k in range(1, j + 1):
            actual = sum(sum(x for s, x in enumerate(u) if s.bit_count() == k)
                         for _, u in layer) / len(layer)
            expected = sum(x * comb(s.bit_count(), k) * comb(n - s.bit_count(), j - k)
                           for s, x in enumerate(q)) / comb(n, j)
            close(actual, expected)
        children = []
        mean = 0.0
        for v, u in layer:
            g = potential(v, u, A)
            b = sum(u)
            r = sum(x for s, x in enumerate(u) if s.bit_count() >= 2)
            budget = r * (1.5 + 2 * log(b / r)) if r else 0
            budget += sum(s.bit_count() * cost(A, s.bit_count() - 1) * x
                          for s, x in enumerate(u) if s.bit_count() >= 2)
            change = (j - 1) * g
            for i in range(j):
                restricted = restrict_pair(v, u, i, A)
                change -= 0.5 * sum(potential(y, z, A) for y, z in restricted)
                children.extend(restricted)
            upper(change, budget)
            mean += change
        drift[j] = mean / len(layer)
        layer = children
    # Integrating the Bernstein form of the drift gives this exact telescoping sum.
    close(drift[1], 0)
    close(history[n] - n * history[1],
          sum(n * drift[j] / (j * (j - 1)) for j in range(2, n + 1)))
    return len(layer)


def verify(f, A, eta, rng, deep):
    n = len(f).bit_length() - 1
    a = [x / len(f) for x in walsh(f)]
    spec = [(s, s.bit_count(), x * x) for s, x in enumerate(a) if s and x]
    I = sum(k * x for _, k, x in spec)
    delta = sum((k - 1) * x for _, k, x in spec)
    c = cost(A, 1)
    r = 1 - (2 + 2 * eta) / A
    z = sum(k ** r * x ** (1 - 1 / (A * k)) for _, k, x in spec)
    upper(z, e ** ((c + 5 / 3 + 2 / (e * eta)) / A) * I)
    moment = [k ** (1 / 6) * x ** (1 - 1 / (3 * k)) for _, k, x in spec]
    upper(sum(moment), 10 * I)
    upper(sum(z for z, (_, k, _) in zip(moment, spec) if k >= 2), 163 * delta)
    d = rng.randint(1, n)
    selected = [(k, x) for _, k, x in spec if k <= d and rng.randrange(3)]
    mass = sum(k * x for k, x in selected)
    if mass:
        upper(sum(h(x) for _, x in selected),
              mass * (2 * log(d) + A * log(I / mass) + c + 8 / 3 + 2 / e))
    if not deep:
        return 0
    q = [0.0] * len(f)
    for s, k, x in spec:
        if rng.randrange(4):
            q[s] = x * 10 ** rng.uniform(-3, 3)
    m = sum(s.bit_count() * y for s, y in enumerate(q))
    if m:
        rhs = m * (A * log(I / m) + c + 5 / 3 + 2 / (e * eta))
        rhs += (2 + 2 * eta) * sum(k * q[s] * log(k) for s, k, _ in spec)
        upper(potential(a, q, A), rhs)
    return orders(a, q, A)


def main():
    exact_integrals(40)
    rng = Random(2389)
    cases = paths = deep_count = 0
    for n in range(1, 10):
        size = 1 << n
        if n <= 4:
            tests = product((-1, 1), repeat=size)
        else:
            tests = ([rng.choice((-1, 1)) for _ in range(size)] for _ in range(25))
        for f in tests:
            A = (2.0001, 2.1, 2.5, 3.0, 7.0)[cases % 5]
            eta = (0.01, 0.25, 0.5, 1.0)[cases % 4]
            deep = n <= 3 or (n == 4 and cases % 2048 == 0) or (n == 5 and cases % 13 == 0)
            paths += verify(f, A, eta, rng, deep)
            cases += 1
            deep_count += int(deep)
    print(f"{cases} sign tests, {deep_count} deletion trees, {paths} ordered signed paths")
    print("Exact integrals through degree 40")


if __name__ == "__main__":
    main()
