"""Regenerate the exact table. Run with an executable path and a step limit."""
from fractions import Fraction
import csv
import subprocess
import sys


def solve(path, gap, k):
    result = subprocess.check_output([path, str(gap), str(k)], text=True)
    values = dict(row.split() for row in result.splitlines())
    total = int(values.pop("walks"))
    mean = Fraction(values.pop("mean"))
    hist = {int(m): int(c) for m, c in values.items()}
    assert all(1 <= m <= k and c > 0 and c % 4 == 0 for m, c in hist.items())
    assert total == sum(hist.values())
    assert total*mean == sum(m*c for m, c in hist.items())
    return total, mean, hist


def main():
    path, limit = sys.argv[1], int(sys.argv[2])
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["steps", "N", "K", "walks", "mean", "decimal"] +
                 [f"count_{i}" for i in range(1, limit+1)])
    for n in range(1, limit+1):
        total, mean, hist = solve(path, 1, n)
        for gap in range(1, n+1):
            if n % gap:
                continue
            k = n // gap
            if gap > 1 and k > 2:
                other, mean, hist = solve(path, gap, k)
                assert total == other
            elif k <= 2:
                mean, hist = Fraction(k), {k: total}
            assert sum(hist.values()) == total
            out.writerow([n, gap, k, total, mean, f"{float(mean):.10f}"] +
                         [hist.get(i, 0) for i in range(1, limit+1)])
            sys.stdout.flush()


if __name__ == "__main__":
    main()
