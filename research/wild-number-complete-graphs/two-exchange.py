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
    assert mode in (1, 2, 3, 4, 5, 6, 7)
    assert sigma == {1: [4968, 5880, 6639, 6732], 2: co["SIGMA"][2:],
                     3: [5616]*4, 4: co["SIGMA"][2:], 5: [7200]*4,
                     6: [4584, 6456, 6984, 7020], 7: [6228, 8712, 9936, 10368]}[mode]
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
    rows = {}
    for m, (idx, lower, upper, *terms) in enumerate(starts, 176):
        assert idx == m and len(terms) == 8
        if mode in (2, 4, 6, 7) and 464 <= m < 528 and m % 8 == 0:
            tables = make_tables(528 - m)
        initial = Fraction(lower, 10**8) + co["three_pieces"](m, terms, planes)
        # Undo the original normalization. Values are in units of 1/72.
        cost = {k: co["loss"](m, k, tables[k]) * co["SIGMA"][k] for k in tables}
        rows[m] = initial, cost
        assert 0 <= upper <= 10**8
    rho = 0
    if mode in (3, 5):
        # singleton_bound includes the old normalization. Undo it before
        # dividing by the new net threshold. Allow 29 rather than 28 for
        # the unmarked group at a doubly labelled triple.
        rho = Fraction(29, 28) * sum(co["singleton_bound"](k, data) *
                                     co["SIGMA"][k] / prices[k] for k in tables)
    return mode, prices, rows, rho


def margin(prices, rows, limit, q):
    assert min(prices[2:]) > 72 * q
    return min((start - sum(c / (prices[k] - 72*q) for k, c in cost.items()), m)
               for m, (start, cost) in rows.items() if m <= limit)


def isolated_cases(prices, rows):
    # Allow credit for centres with more than t distinct labels, then
    # reserve 540 units of degree per vertex of the cycles already found.
    N = 599606337852121600000
    for t, ppm, mean, length, minimum in [(1, 471, 6, 62, 64068),
                                         (2, 239, Fraction(8, 3), 188, 45687)]:
        threshold = {k: prices[k] - 72 * 4 * t for k in range(2, 6)}
        low = Fraction(min(threshold.values()), 72)
        assert low > mean
        gap, at = min(((low - mean)*start - low*sum(c / threshold[k] for k, c in cost.items()), m)
                      for m, (start, cost) in rows.items())
        allowance = Fraction(4 * (32 - t) * ppm, 10**6) + Fraction(540 * length * 10**14, N)
        print(f"mode 4 t = {t}: surplus {floor(gap*10**6)} ppm at {at}, "
              f"budget {floor(allowance*10**6)+1} ppm")
        assert gap >= Fraction(minimum, 10**6) > allowance
    # Walk counts for mean degrees at least 6 and 8/3 after pruning.
    assert 5**30 > N
    assert 8**93 > N**4


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    mode, prices, rows, rho = bounds(sys.stdin)
    if mode == 1:
        checks = [(366, 0, 350), (333, 8, 750), (301, 18, 350),
                  (207, 35, 650), (176, 40, 2400)]
    elif mode == 2:
        checks = [(528, 8, 513)]
    elif mode == 6:
        checks = [(528, 6, 601)]
    elif mode == 7:
        # The same raw charges work with several different normalizations.
        caps = [0, 0, 15, 20, 24, 25]
        for moves, limit, target in [(4, 528, 14438), (5, 430, 95), (6, 308, 42)]:
            rates = [p + 144 * (5-moves) * u for p, u in zip(prices, caps)]
            value, at = margin(rates, rows, limit, 0)
            ppm = floor(10**6 * value)
            print(f"mode 7 m <= {limit} moves = {moves}: {ppm} ppm (minimum at {at})")
            assert ppm >= target
        rates = [p + 54*u for p, u in zip(prices, caps)]
        value, at = margin(rates, rows, 528, 0)
        ppm = floor(10**6 * value)
        print(f"mode 7 matching alternative: {ppm} ppm (minimum at {at})")
        assert ppm >= 2037
        return
    elif mode == 4:
        isolated_cases(prices, rows)
        return
    else:
        net = 78 if mode == 3 else 100
        assert prices[2:] == [72 * net] * 4
        assert rho > 0
        checks = ([(254, 1), (221, 10), (208, 13), (193, 16)] if mode == 3 else
                  [(203, 1), (192, 5), (178, 10)])
        for limit, core in checks:
            assert net > 2 * (core - 1)
            gap, at = min(((net - 2*(core - 1))*start - sum(cost.values())/72
                           - net * rho * Fraction(3*m - 528, 2), m)
                          for m, (start, cost) in rows.items() if m <= limit)
            print(f"mode {mode} m <= {limit} core = {core}: surplus {floor(gap*10**6)} ppm at {at}")
            assert gap > 0
        return
    for limit, q, target in checks:
        value, at = margin(prices, rows, limit, q)
        ppm = floor(10**6 * value)
        print(f"mode {mode} m <= {limit} q = {q}: {ppm} ppm (minimum at {at})")
        assert ppm >= target


if __name__ == "__main__":
    main()
