"""Check the Salem autocorrelation certificate and the finite-grid construction."""

from cmath import exp
from fractions import Fraction
from math import ceil, pi


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def correlations(coefficients):
    size = len(coefficients)
    return {
        lag: sum(
            coefficients[j + lag] * coefficients[j].conjugate()
            for j in range(max(0, -lag), min(size, size - lag))
        )
        for lag in range(1 - size, size)
    }


def check_salem(period):
    p = [1, 1, 0] + [-1] * (period - 3) + [0, 1, 1]
    native = correlations(p)
    minus = multiply(p, [-1, 1])
    seed = [-1, -1, 0, 1]
    expected = [0] * len(minus)
    for j, coefficient in enumerate(seed):
        expected[period + j] += coefficient
        expected[3 - j] -= coefficient
    assert minus == expected
    assert sum(p) == 7 - period and native[0] == period + 1
    assert (period - 7) ** 2 <= sum(map(abs, native.values())) <= (period + 1) ** 2
    negative = correlations(minus)
    positive = correlations(multiply(p, [1, 1]))
    support = {k for k, value in negative.items() if value}
    assert negative[0] == 6 and sum(map(abs, negative.values())) == 36
    assert len(support) <= 31 and sum(positive.values()) == 4 * (period - 7) ** 2
    margin = sum(map(abs, positive.values())) - 2 * sum(abs(positive[k]) for k in support)
    assert margin >= 6 * positive[0]
    for s, t in [(1, 0), (0, 1), (1, 1), (1, Fraction(1, 997))]:
        cost = sum(abs(s * negative[k] + t * positive[k]) for k in positive)
        assert cost >= 6 * (s * negative[0] + t * positive[0])


def grid_transform(values):
    q = len(values)
    return [
        sum(value * exp(-2j * pi * j * k / q) for j, value in enumerate(values)) / q
        for k in range(q)
    ]


def root_product(roots):
    result = [1]
    for root in roots:
        result = multiply(result, [-root, 1])
    return result


def check_grid(q, first, second):
    profile = [first * exp(2j * pi * j / q) + second * exp(4j * pi * j / q)
               for j in range(q)]
    cost = abs(first) + abs(second)
    measured_cost = sum(map(abs, grid_transform(profile)))
    assert abs(cost - measured_cost) < 1e-11
    layers = max(1, ceil(4 * cost))
    roots = [exp((2j * pi * j + shift) / q) for j, shift in enumerate(profile)]
    polynomial = root_product(roots)
    assert sum(map(abs, polynomial)) <= 2.5 ** layers + 1e-9
    product = [1]
    for b in range(layers):
        subprofile = [profile[(layers * r + b) % q] / layers for r in range(q)]
        assert sum(map(abs, grid_transform(subprofile))) <= cost / layers + 1e-11
        rotation = exp(2j * pi * b / (layers * q))
        points = [rotation * exp((2j * pi * r + shift) / q)
                  for r, shift in enumerate(subprofile)]
        cell = root_product(points)
        assert sum(map(abs, cell)) <= 2.5 + 1e-9
        product = multiply(product, cell)
    for k, coefficient in enumerate(product):
        expected = 0 if k % layers else polynomial[k // layers]
        assert abs(coefficient - expected) < 1e-8
    return layers


def main():
    for period in range(90, 301, 30):
        check_salem(period)
    assert check_grid(8, 0.4, 0.5j) == 4
    assert check_grid(9, 0.32j, 0.21) == 3
    assert check_grid(11, 0.14, 0.02j) == 1
    assert check_grid(7, 0.59j, 0.18) == 4
    print("Eight exact Salem cost certificates and four complex-grid lift checks passed.")


if __name__ == "__main__":
    main()
