"""Exact examples for the finite-schedule proof. Python 3, standard library only."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm


def require(condition):
    if not condition:
        raise ArithmeticError("dice construction check failed")


def dice(n, m, settings):
    """Return integer labels with integer multiplicities, before the final draw reduction."""
    pairs = list(combinations(range(n), 2))
    groups = [(i, j, r) for r in range(1, m + 1) for i, j in pairs]
    q = 4 * m * m + 2
    p = F(1, 8 * m * (n - 1))
    laws = [Counter() for _ in range(n)]
    for k, (i, j, r) in enumerate(groups):
        a, d, c = (q ** (len(groups) + 3 * k + h) for h in range(3))
        b = r * d - (r - 1) * a
        low = q ** (len(groups) - 1 - k)
        x = settings.get((i, j, r), F(0))
        require(abs(x) <= 1)
        for sign in (-1, 1):
            laws[i][sign * a] += p
            laws[j][sign * d] += p
            for bit in (-1, 1):
                laws[i][sign * b + bit * low] += p * (1 + bit * x) / 2
                laws[i][sign * c + bit * low] += p * (1 - bit * x) / 2
    for law in laws:
        law[0] = 1 - sum(law.values())
        require(min(law.values()) >= 0 and sum(law.values()) == 1)
    den = lcm(*(w.denominator for law in laws for w in law.values()))
    shift = 1 - min(min(law) for law in laws)
    faces = [{z + shift: int(den * weight) for z, weight in law.items() if weight}
             for law in laws]
    require(all(sum(law.values()) == den and min(law) > 0 for law in faces))
    return faces


def rolls(law, t):
    counts = {0: 1}
    for _ in range(t):
        out = Counter()
        for s, num in counts.items():
            for face, freq in law.items():
                out[s + face] += num * freq
        counts = out
    return counts


def margins(faces, t):
    """Convolve each die separately, then count wins and losses by sorted totals."""
    sums = [rolls(law, t) for law in faces]
    result = {}
    for i, j in combinations(range(len(faces)), 2):
        left = right = balance = 0
        for z in sorted(sums[i].keys() | sums[j].keys()):
            a, b = sums[i].get(z, 0), sums[j].get(z, 0)
            balance += a * right - b * left
            left += a
            right += b
        result[i, j] = F(balance, left * right)
    return result


def check(n, schedule):
    """Columns are the pairs in lexicographic order. Entries give signed margins in units."""
    m = len(schedule)
    pairs = list(combinations(range(n), 2))
    targets = [dict(zip(pairs, (F(v, 2**100) for v in row), strict=True)) for row in schedule]
    settings = {}
    p = F(1, 8 * m * (n - 1))
    for t, target in enumerate(targets, 1):
        earlier = margins(dice(n, m, settings), t)
        for i, j in pairs:
            settings[i, j, t] = (target[i, j] - earlier[i, j]) / (2 * t * p**(2 * t))
    # Rebuild once with all later settings active. Use the same dice at every time.
    faces = dice(n, m, settings)
    for t, target in enumerate(targets, 1):
        require(margins(faces, t) == target)
    print(f"{n} dice, {m} roll counts: all {m * len(pairs)} margins exact")


if __name__ == "__main__":
    check(3, [(1, -1, 1), (-1, 0, -2), (0, 2, 0)])
    check(2, [(1,), (0,), (-1,), (0,)])
