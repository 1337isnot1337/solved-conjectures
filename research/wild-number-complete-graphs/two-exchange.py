"""Exact bounds for the two-exchange estimates. See two-exchange.md."""

from fractions import Fraction
from math import floor
from pathlib import Path
from runpy import run_path
import sys


def bounds(source):
    # Reuse the same degree, support, coarsening and marked-block inequalities.
    co = run_path(str(Path(__file__).with_name("cost-one.py")))
    mode, *sigma = map(int, next(source).split())
    assert mode in (1, 2, 3)
    assert sigma == {1: [4968, 5880, 6639, 6732], 2: co["SIGMA"][2:], 3: [5328]*4}[mode]
    prices = [0, 0] + sigma
    planes = [tuple(map(int, next(source).split())) for _ in range(4)]
    assert [r[:3] for r in planes] == [(2, 2, 7), (2, 3, 6), (2, 4, 5), (3, 4, 4)]
    assert all(len(row) == 9 and min(row) >= 0 for row in planes)
    starts = [tuple(map(int, next(source).split())) for _ in range(353)]
    data, fees = co["read_marks"](source)

    def make_tables(limit):
        marks = {s: co["witness"](s, data[s], fees[s], loss_limit=limit) for s in data}
        return {k: co["charge_table"](k, data, marks) for k in co["CASES"]}

    tables = make_tables(352)
    rows, isolated = {}, {}
    for m, (idx, lower, upper, *terms) in enumerate(starts, 176):
        assert idx == m and len(terms) == 8
        if mode == 2 and 464 <= m < 528 and m % 8 == 0:
            tables = make_tables(528 - m)
        initial = Fraction(lower, 10**8) + co["three_pieces"](m, terms, planes)
        # Undo the original normalization. Values are in units of 1/72.
        cost = {k: co["loss"](m, k, tables[k]) * co["SIGMA"][k] for k in tables}
        rows[m] = initial, cost
        assert 0 <= upper <= 10**8
        singles = (3*m - 528) // 2
        isolated[m] = Fraction(upper * singles, 10**8 * 496)
    return mode, prices, rows, isolated


def margin(prices, rows, limit, q):
    assert min(prices[2:]) > 72 * q
    return min((start - sum(c / (prices[k] - 72*q) for k, c in cost.items()), m)
               for m, (start, cost) in rows.items() if m <= limit)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    mode, prices, rows, isolated = bounds(sys.stdin)
    if mode == 1:
        checks = [(366, 0, 350), (333, 8, 750), (301, 18, 350),
                  (207, 35, 650), (176, 40, 2400)]
    elif mode == 2:
        checks = [(528, 8, 513)]
    else:
        assert prices[2:] == [72 * 74] * 4
        for limit, core in [(201, 1), (183, 10), (177, 13)]:
            gap, at = min(((74 - 2*(core - 1))*start - sum(cost.values())/72 - 90*isolated[m], m)
                          for m, (start, cost) in rows.items() if m <= limit)
            print(f"mode 3 m <= {limit} core = {core}: surplus {floor(gap*10**6)} ppm at {at}")
            assert gap > 0
        return
    for limit, q, target in checks:
        value, at = margin(prices, rows, limit, q)
        ppm = floor(10**6 * value)
        print(f"mode {mode} m <= {limit} q = {q}: {ppm} ppm (minimum at {at})")
        assert ppm >= target


if __name__ == "__main__":
    main()
