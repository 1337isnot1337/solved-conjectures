"""Illustrations of the ratio-list proof with exact rational arithmetic."""

from fractions import Fraction as F
from itertools import product


def require(condition):
    if not condition:
        raise ArithmeticError("failed a ratio-list check")


def check_lists():
    count = 0
    for ratio in (F(1, 2), F(1, 37), F(3, 701)):
        u = [ratio**i for i in range(6)]
        ratios = {x / y for x in u for y in u}
        require(len(ratios) == 2 * len(u) - 1)
        for a, b in product(range(9), repeat=2):
            z, s = F(a, 8), 1 + F(b, 8)
            direct = [tuple(int(16 * (((z + s*x) / (4*y)) % 1))
                            for y in u) for x in u]
            require(len(set(direct)) == len(u))
            shifts = {y: (z / (4*y)) % 1 for y in u}
            scales = {r: (s * r / 4) % 1 for r in ratios}
            sums = [shifts[y] + scales[x/y] for x in u for y in u]
            step = min(1 - (16 * t) % 1 for t in sums) / 32
            require(max(shifts.values()) + step < 1)
            for eps in (0, step):
                encoded = [tuple(int(16 * (shifts[y] + scales[x/y] + eps)) % 16
                                 for y in u) for x in u]
                require(encoded == direct)
            require(all((16 * (t + step)) % 1 for t in sums))
            count += 1
    return count


def runs():
    exponents = [1]
    for length in range(1, 41):
        for _ in range(length):
            gap = (length + 1)**4
            require(gap >= len(exponents)**2)
            exponents.append(exponents[-1] + gap)
        block = exponents[-length-1:]
        require(len({i - j for i in block for j in block}) == 2 * length + 1)
    return len(exponents) - 1


if __name__ == "__main__":
    print("modular lists with boundary perturbations", check_lists())
    print("increments in constant-gap runs", runs())
