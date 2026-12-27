"""Cells of the saddle t for tilt.cpp: contiguous decimal intervals with ratio at most 1.01.

python3 cells.py                 prints one argument list per line
python3 cells.py --check LOG     checks that LOG reports every cell exactly once as passed
"""
import re
import sys
from decimal import ROUND_FLOOR, Decimal

RANGES = ((2, 81, ".0014", ".0045"), (1, 340, ".0045", ".2415"), (0, 81, ".0045", ".5"))


def cells(a, b):
    a, b = Decimal(a), Decimal(b)
    while a < b:
        c = min(b, (a * Decimal("1.01")).quantize(Decimal("0.0000001"), ROUND_FLOOR))
        yield f"{a}:{c}"
        a = c


if len(sys.argv) == 1:
    for mode, n0, a, b in RANGES:
        todo = list(cells(a, b))
        for i in range(0, len(todo), 4):
            print(mode, n0, ".04", "1.07", "0", *todo[i : i + 4])
else:
    found, margins = [], []
    for line in open(sys.argv[2]):
        m = re.match(r"ok (\d) \[([^\]]+)\] .* worst=(\S+) .* tail=(\S+) ", line)
        assert m, line
        found.append((int(m.group(1)), m.group(2)))
        margins.append((min(float(m.group(3)), float(m.group(4))), m.group(1), m.group(2)))
    wanted = [(mode, c) for mode, _, a, b in RANGES for c in cells(a, b)]
    assert sorted(found) == sorted(wanted), (len(found), len(wanted))
    print(len(found), "cells passed, smallest margin", min(margins))
