"""Exact local inequalities in the exterior matching reconstruction proof."""

from fractions import Fraction
from itertools import combinations_with_replacement


def endpoint_types():
    for e in (1, 2, 3):
        for j in range(3, 3 + 2 * e):
            for d in range(j, 9):
                if j != 3 or d >= 6:
                    yield e, j, d


def permits(x, y):
    e, j, d = x
    t = y[2]
    return t + 2 * j >= 14 and ((e, j) != (1, 4) or d + t >= 12)


def mean(pair, cost):
    return sum(Fraction(cost(e, d), j) for e, j, d in pair) / sum(
        Fraction(1, j) for _, j, _ in pair
    )


def main():
    types = list(endpoint_types())
    pairs = [
        (x, y) for x, y in combinations_with_replacement(types, 2)
        if permits(x, y) and permits(y, x)
    ]
    d_min = min(mean(pair, lambda e, d: d) for pair in pairs)
    cost_min = min(mean(pair, lambda e, d: 2 * d + 3 * e) for pair in pairs)
    assert d_min >= Fraction(14, 3) and cost_min >= 15
    print(f"{len(types)} types, {len(pairs)} pairs, minima {d_min} and {cost_min}")

    sizes = []
    for s in range(1, 37):
        upper = 3 * s + Fraction(s * s, 12)
        lower = max(Fraction(14 * s, 3), Fraction(15 * s - 108, 2))
        if lower <= upper:
            sizes.append(s)
    assert sizes == [36]
    equal_pairs = [
        (x, y) for x, y in pairs if x[0] == y[0] == 1
        and mean((x, y), lambda e, d: d) <= 6
    ]
    assert equal_pairs == [((1, 4, 6), (1, 4, 6))]
    print("Only size 36 with both types (1, 4, 6) reaches equality.")
    print("Four added neighbours would require four different pairs on two vertices.")


if __name__ == "__main__":
    main()
