"""Exact closure costs for COMPATIBLE.md. Run with Python 3.12+."""
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import tempfile

LAMBDA = Q(483, 250)


def weight(length):
    return LAMBDA ** -(length // 2) + LAMBDA ** -((length - 1) // 2)


def small_profiles():
    source = Path(__file__).with_name("closure.cpp")
    with tempfile.TemporaryDirectory() as tmp:
        program = Path(tmp) / "closure"
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-pedantic",
             source, "-o", program],
            check=True,
        )
        data = subprocess.check_output([program], text=True)
    rows = [tuple(map(int, line.split())) for line in data.splitlines()]
    assert len(rows) == 396 and sum(row[-1] for row in rows) == 4500408
    bound, example = max(
        (sum(n * weight(length) for length, n in enumerate(row[:-1], 17)),
         row[:-1]) for row in rows
    )
    assert 1000000 * bound < 44800
    print("17 to 21", len(rows), "profiles, maximum", example, float(bound))
    return bound


def longer_scales():
    # A pair of short-prefix boxes has at most one matching edge in a cell.
    # Two rows have at most one column in common. At 4 by 8 this allows
    # at most 8 + binom(4, 2) edges, and at 2 by 2 it allows at most 3.
    lower = 3 * 14
    total = Q(0)
    for power, threshold in ((32, 21034), (64, 1337), (128, 5)):
        last = (4 * power - 1) // 3
        cost = sum(
            weight(length) * lower * (1 << max(0, (length - power - 1) // 2))
            for length in range(power + 1, last + 1)
        )
        assert 1000000 * cost < threshold
        print(power, "scale", float(cost))
        total += cost
        lower *= 1 << (last - power)
    # Cost at P is at most P*(23/25)^P for P >= 256.
    ratio = Q(23, 25)
    assert 8 < ratio ** 6 * LAMBDA ** 4
    assert 84 * LAMBDA < 3 * 2 ** 10
    assert 2 * ratio ** 256 < Q(1, 2)
    tail = 2 * 256 * ratio ** 256
    assert 1000000 * tail < 1
    print("256 and up", float(tail))
    return total + tail


if __name__ == "__main__":
    cost = small_profiles() + longer_scales()
    assert cost < Q(42, 625) < 2 - LAMBDA
    assert 3 * cost < 3 - LAMBDA
    assert LAMBDA ** 20 > 2 ** 19
    assert 2 + 3 / (2 - LAMBDA) < 47
    assert 1 + LAMBDA - 2 * cost > Q(47, 17)
    print("pair of branches", float(cost), "budget", float(2 - LAMBDA))
