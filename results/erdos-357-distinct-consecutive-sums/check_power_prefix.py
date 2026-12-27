"""Direct checks of the extension after a bounded initial set of marks."""

from pathlib import Path
from runpy import run_path

power = run_path(str(Path(__file__).with_name("check_power.py")))
mark = power["mark"]
cuts = power["cuts"]
parameters = power["parameters"]


def check(d):
    p = parameters(d)
    b = 7*p // 10
    height = (p - 1) // 100 - 1
    rows = cuts(d, p)
    rows[-1] = rows[-1][0], p // 2
    points = [b + mark(d, p, k, j) for k, (s, t) in enumerate(rows)
              for j in range(s, t + 1)]
    gaps = [y - x for x, y in zip(points, points[1:])]
    assert 10*len(points) >= d*p and points[0] == b
    assert 2*height < b < min(gaps)
    assert all(a < c for a, c in zip(gaps, gaps[1:]))
    # The old marks may form any Sidon set in [0,height]. Test every possible
    # old value simultaneously against the two-new versus one-new case.
    # Equality x + y = z + a with x,y,z new and a old forces x + y - z in
    # [0,height]. The pointer tracks the largest z at most x + y.
    compared = 0
    for i, x in enumerate(points):
        k = i
        for j in range(i, len(points)):
            total = x + points[j]
            while k + 1 < len(points) and points[k + 1] <= total:
                k += 1
            assert total - points[k] > height
            compared += 1
    assert compared == len(points)*(len(points) + 1)//2
    return p, height, len(points), compared


if __name__ == "__main__":
    print("row count, prime, old height, new marks, sums checked", 3, *check(3))
