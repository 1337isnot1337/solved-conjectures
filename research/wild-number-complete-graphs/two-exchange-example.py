"""A common failure among all cost-one moves, and actual wins in two exchanges."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import re
from runpy import run_path


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    # Use the independent connectivity tests from the earlier single-cut example.
    here = Path(__file__).parent
    test = run_path(str(here / "switch33.py"))
    exchange, failed = test["exchange"], test["failed"]
    source = (here / "WildExchangeExample.lean").read_text()
    rows = re.findall(r"^  \| +(\d+) => 0x([0-9a-f]{51})$", source, re.M)
    assert [int(i) for i, _ in rows] == list(range(33))
    palette = [[(int(row, 16) >> (6*x)) & 63 for x in range(34)] for _, row in rows]
    test["check_palette"](palette)
    start = [x // 3 for x in range(34)]
    assert failed(start, palette) == [12]
    assert test["components"](start, palette[12]) == [(0, 1), tuple(range(2, 12))]
    ordinary = range(33)
    forbidden = {frozenset((row[33], x, y)) for row in palette
                 for x, y in enumerate(row) if x < y < 33}
    costs = Counter()
    counts, moves = [], 0
    for x, y in combinations(ordinary, 2):
        if start[x] == start[y]:
            continue
        moves += 1
        middle = exchange(start, x, y)
        bad = failed(middle, palette)
        assert bad and (12 not in bad) == (x < 6 <= y)
        if 12 in bad:
            continue
        costs[len(bad)] += 1
        if len(bad) != 1:
            continue
        assert bad == [3]
        wins = 0
        for u, v in combinations(ordinary, 2):
            if middle[u] == middle[v] or len({x, y, u, v}) < 4:
                continue
            if {middle[u], middle[v]} == {start[x], start[y]}:
                continue
            if not failed(exchange(middle, u, v), palette):
                wins += 1
        counts.append(wins)
        print(x, y, bad[0], wins)
    assert len(forbidden) == 507 and moves == 495
    assert costs == {1: 13, 2: 99, 3: 36, 4: 10, 5: 2, 6: 2}
    assert (min(counts), sum(counts)) == (11, 512)
    assert not failed(exchange(exchange(start, 0, 18), 8, 19), palette)
    print(len(forbidden), sorted(costs.items()), min(counts), sum(counts))


if __name__ == "__main__":
    main()
