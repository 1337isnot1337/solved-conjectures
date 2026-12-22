"""Check all the supplied histograms without using the C++ enumerator."""
import csv
import gc
import sys
from fractions import Fraction
from pathlib import Path

from collections import defaultdict

from split import solve, halves
from tail import all_collinear


def check_patterns():
    # Each pattern includes the two horizontal guard edges.
    words = ("LDLULDLUUURRRDR", "LDLULDLUUURDRURDR", "LDLUULDDLUUURRRDR")
    step = dict(R=(1, 0), L=(-1, 0), U=(0, 1), D=(0, -1))
    for p in words:
        x, y = 4, 1
        used = {(x, y)}
        for char in p:
            dx, dy = step[char]
            x, y = x+dx, y+dy
            assert (x, y) not in used
            used.add((x, y))
        assert (x, y) == (4, 2)
        box = {(u, v) for u in range(4) for v in range(4)}
        assert used - box == {(4, 1), (4, 2)}
        assert box - used == ({(1, 2), (2, 2)} if p == words[0] else set())
        for q in words:
            assert p == q or p not in q
            assert not any(p[-j:] == q[:j] for j in range(1, min(len(p), len(q))))


    # The word for the entropy bound for all gaps N >= 2.
    word = "LD"+"L"*5+"UR"+"RURUULLDD"+"LUUURRRRRDDDR"
    positions = [(6, 1)]
    for c in word:
        x, y = positions[-1]
        dx, dy = step[c]
        positions.append((x+dx, y+dy))
    assert len(set(positions)) == len(positions) and positions[-1] == (6, 2)
    assert {(x, y) for x in range(6) for y in range(6)
            if x in (0, 5) or y in (0, 5)} <= set(positions)
    assert positions.index((3, 2)) == positions.index((2, 2))+1
    for v, alt in [((2, 2), (3, 1)), ((3, 2), (2, 3))]:
        changed = positions.copy()
        changed[changed.index(v)] = alt
        assert len(set(changed)) == len(changed)
        assert all((x-u, y-v) in step.values()
                   for (x, y), (u, v) in zip(changed, changed[1:]))


def check_triples():
    # The second marble is the origin after cutting at step eight.
    used, forward = defaultdict(int), defaultdict(int)
    allbits = 0
    for i, path in enumerate(halves(8)):
        bit = 1 << i
        allbits |= bit
        for p in path[1:]:
            used[p] |= bit
        forward[path[4], path[8]] |= bit

    def det(a, b):
        return a[0]*b[1] - a[1]*b[0]

    # The four determinants omit marbles one through four, respectively.
    masks = {}
    for a in {path[4] for path in halves(4)}:
        masks[a] = [0]*4
        for (c, d), bits in forward.items():
            areas = (det(c,d), det(a,c)-det(a,d)+det(c,d), det(a,d), det(a,c))
            for i, area in enumerate(areas):
                if not area:
                    masks[a][i] |= bits
    triples = [0]*4
    perfect = 0
    for path in halves(8):
        valid = allbits
        for p in path[1:]:
            valid &= ~used[p]
        both = valid
        for i, bits in enumerate(masks[path[4]]):
            both &= bits
            triples[i] += (valid & bits).bit_count()
        perfect += both.bit_count()
    assert perfect == 240500
    assert [x-perfect for x in triples] == [1705496, 921336, 922528, 1784000]


def check(start, end):
    count = 0
    with Path(__file__).with_name("exact.csv").open() as f:
        for row in csv.DictReader(f):
            n, gap, k = (int(row[x]) for x in ("steps", "N", "K"))
            if not start <= n <= end:
                continue
            assert gap*k == n
            hist = solve(gap, k)
            expected = {int(x[6:]): int(v) for x, v in row.items()
                        if x.startswith("count_") and int(v)}
            assert hist == expected, (gap, k, hist, expected)
            if gap <= 4 and k >= 2:
                assert all_collinear(gap, k) == hist[k]
            total = sum(hist.values())
            assert total == int(row["walks"])
            mean = Fraction(sum(m*v for m, v in hist.items()), total)
            assert mean == Fraction(row["mean"])
            assert row["decimal"] == f"{float(mean):.10f}"
            count += 1
            gc.collect()
            if k == 1:
                print(f"All gaps at length {n} passed", flush=True)
    assert count == sum(end//a - (start-1)//a for a in range(1, end+1))
    print(f"Checked {count} histograms and the local patterns")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    check_patterns()
    check_triples()
    check(*(map(int, sys.argv[1:]) if len(sys.argv) > 1 else (1, 20)))
