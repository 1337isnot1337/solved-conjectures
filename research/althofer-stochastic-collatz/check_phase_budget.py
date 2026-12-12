"""Exact finite checks for phase-budget.md. No numerical cutoff for the theorem."""

from fractions import Fraction
from itertools import combinations, product


def valuation(n, p):
    assert n
    e = 0
    while n % p == 0:
        e += 1
        n //= p
    return e


def norm(z, p):
    return Fraction(p) ** (valuation(z.denominator, p) - valuation(z.numerator, p))


def trajectory(start, signs):
    states = [start]
    shifts = [0]
    for sign in signs:
        if states[-1] == 1:
            break
        numerator = 3 * states[-1] + sign
        k = valuation(numerator, 2)
        states.append(numerator >> k)
        shifts.append(shifts[-1] + k)
    return states, shifts


def phases(states, shifts):
    j = 0
    while j < len(states) - 1:
        s = 1 if states[j] % 4 == 1 else -1
        r = valuation(states[j] - s, 2)
        if r == 2:
            assert states[j] % 8 in (3, 5)
            j += 1
            continue
        a = j
        while j < len(states) - 1 and (states[j] - s) % 8 == 0:
            assert shifts[j + 1] - shifts[j] in (1, 2)
            assert states[j] % 8 in (1, 7)
            j += 1
        assert j > a
        yield a, j, s, r


def check_path(x, signs):
    n, shifts = trajectory(x, signs)
    t = len(n) - 1
    scale = [Fraction(2**w, 3**j) for j, w in enumerate(shifts)]
    blocks = list(phases(n, shifts))
    assert sum(b - a for a, b, _, _ in blocks) == sum(
        v % 8 in (1, 7) for v in n[:-1]
    )
    counts = 0
    for m in range(1, len(blocks) + 1):
        for chosen in combinations(blocks, m):
            previous_end = previous_d = 0
            previous_z = Fraction(0)
            local_product = Fraction(1)
            bound = (x + 1) * (t + 2) ** m
            for a, b, s, r in chosen:
                z = scale[a] * (n[a] - s)
                assert all(scale[j] * (n[j] - s) == z for j in range(a, b + 1))
                d = shifts[a] + r
                assert norm(z, 2) == Fraction(1, 2**d)
                assert norm(z, 3) <= 3**a
                assert d - previous_d >= r - 2
                peak = max(scale[previous_end : a + 1])
                jump = abs(z - previous_z)
                assert 0 < jump <= (t + 2) * peak * (1 if previous_z else x + 1)
                local_product *= jump * norm(z, 2) * norm(z, 3)
                bound *= peak / (scale[a] * 2**r)
                previous_end, previous_d, previous_z = b, d, z
            assert local_product <= bound
            counts += 1
    return len(blocks), counts


if __name__ == "__main__":
    starts = list(range(3, 130, 2)) + [97089, 30752944160769, 2**100 - 1]
    runs = [
        check_path(x, signs)
        for x in starts
        for signs in product((-1, 1), repeat=6)
    ]
    assert max(n for n, _ in runs) >= 3
    print(f"{len(runs)} paths, {sum(k for _, k in runs)} nonempty phase selections")
