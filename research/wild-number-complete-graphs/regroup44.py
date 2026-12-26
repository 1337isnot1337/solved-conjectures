"""Check the six target patterns and example in regroup44.md."""
from ast import literal_eval
from collections import Counter
from itertools import permutations
from pathlib import Path
import re
import subprocess
import tempfile

from profile_prices import KINDS, PARITY, TRIPLES, budget, group, placements, prices, profiles

HERE = Path(__file__).resolve().parent


def patterns():
    """Use the same symmetric differences as the assignment search."""
    text = (HERE / "regroup44.cpp").read_text()
    result = {}
    for name, data in re.findall(r'^    \{"(\w+)", \{([^}]*)\},', text, re.M):
        result[name] = {sum(1 << int(x) for x in t) for t in re.findall(r'"(\d{3})"', data)}
    assert list(result) == ["Full", "Four", "Three", "Pair", "Left", "Right"]
    return result


def classify(marks, targets):
    """Look for a contained target. Map the distinguished five-set to 01234."""
    good = [l for l, odd in PARITY.items() if (marks & odd).bit_count() >= 38]
    assert len(good) == 1
    outside = good[0]
    if marks & PARITY[outside] == PARITY[outside]:
        return "Full"
    diff = PARITY[outside] ^ marks
    changed = [t for i, t in enumerate(TRIPLES) if diff >> i & 1]
    source = sorted(range(9), key=lambda j: bool(outside >> j & 1))
    for left in permutations(range(5)):
        for right in permutations(range(5, 9)):
            image = dict(zip(source, left+right))
            moved = {sum(1 << image[j] for j in source if t >> j & 1) for t in changed}
            # Every missing odd triple must be deleted in the target.
            # Every even triple added to the target must be present.
            for name, toggle in targets.items():
                if (all(t in toggle for t in moved if (t & 31).bit_count() % 2) and
                        all(t in moved for t in toggle if not (t & 31).bit_count() % 2)):
                    return name
    raise AssertionError("unclassified price survivor")


def blockers(lines):
    """Follow the price filter from regroup43.py at the new score."""
    targets = patterns()
    rules = list(prices())
    tests = [placements(r) for r in rules]
    limits = {}
    rows = Counter()
    for p in profiles():
        key = group(p)
        h, j, x, y, _ = key
        if 36+h+3*j != 44 or 6+x-h-j < 4:
            continue
        row = "".join(sorted(k*n for k, n in zip(KINDS[:8], p[:8])))
        assert h == p[9]+p[10]+p[12]+p[13] and 6-h == p[8]+p[11]
        assert len(row) == 9 and set(row) <= set("OICDJ")
        assert sum(dict(O=1, I=1, C=0, D=2, J=4)[c] for c in row) + 2*y == 16+y
        rows[key, row] += 1
        cap = [budget(r, p) for r in rules]
        assert limits.setdefault(key, cap) == cap
    assert rows == {
        ((2, 2, 2, 2, 0), "CDDDDDDOO"): 2, ((2, 2, 2, 1, 0), "DDDDDDIOO"): 4,
        ((2, 2, 2, 0, 1), "CDDDDDJOO"): 2, ((5, 1, 4, 2, 0), "DDDDDOOOO"): 3,
        ((5, 1, 4, 0, 1), "DDDDJOOOO"): 1}
    hits = {key: Counter() for key in limits}
    count = 0
    for line in lines:
        if not line.startswith("leaf "):
            continue
        count += 1
        marks = int(line[5:], 2)
        if marks.bit_count() > 44:
            continue
        keep = list(limits)
        for i, table in enumerate(tests):
            if not keep:
                break
            cost = max((marks & a).bit_count() + 2*(marks & b).bit_count() for a, b in table)
            keep = [k for k in keep if cost <= limits[k][i]]
        if keep:
            pattern = classify(marks, targets)
            for k in keep:
                hits[k][pattern] += 1
    print("profiles", sum(rows.values()), "leaves", count)
    assert count == 176849
    totals = {k: [hits[k][t] for t in targets] for k in sorted(limits)}
    for k in totals:
        print(k, totals[k])
    assert totals == {
        (2, 2, 2, 0, 1): [16, 7, 5, 3, 1, 1], (2, 2, 2, 1, 0): [9, 7, 5, 3, 0, 0],
        (2, 2, 2, 2, 0): [9, 7, 0, 3, 0, 0], (5, 1, 4, 0, 1): [16, 7, 5, 3, 0, 0],
        (5, 1, 4, 2, 0): [9, 7, 0, 3, 0, 0]}


def example():
    """Direct closed-set test and four disjoint covers without the edge bound."""
    source = (HERE / "WildRegroup44.lean").read_text()
    rows = literal_eval(source.split("def exampleRows : Factorization := ")[1].split("\n\n")[0])
    ext = [t << 7 for t in TRIPLES]
    parts = [(u, v, 65408 ^ u ^ v) for u in ext for v in ext
             if u < v < (65408 ^ u ^ v) and not u & v]
    splits = [a for a in range(2, 127, 2) if a & 2 and a.bit_count() == 3]
    assert len(splits) == 10 and len(parts) == 280
    assert all(len(row) == 8 and sum(row) == 65535 for row in rows)
    assert len(rows) == 15 and len({e for row in rows for e in row if e.bit_count() == 2}) == 120

    def closed(row, s):
        return all(e & s in (0, e) for e in row)

    def common(row, t):
        return closed(row, t | 1) or closed(row, 65408 ^ t)

    def entry(row, a):
        return {t for t in ext if not common(row, t) and
                (closed(row, t | a) or closed(row, t | (126 ^ a)))}

    forbidden = {t for row in rows for t in ext if common(row, t)}
    free = [p for p in parts if not forbidden.intersection(p)]
    wins = {}
    for a in splits:
        if any(closed(row, 1 | a) or closed(row, 127 ^ a) for row in rows):
            continue
        banned = set().union(*(entry(row, a) for row in rows))
        wins[a] = sum(not banned.intersection(p) for p in free)
    assert wins == {14: 0, 26: 18, 50: 21, 70: 25, 98: 21}
    price = {t: sum(10*(closed(row, 1 | t) + closed(row, 65408 ^ t)) +
                    sum(closed(row, a | t) + closed(row, (126 ^ a) | t) for a in splits)
                    for row in rows) for t in ext}
    assert min(sum(price[t] for t in p) for p in parts) == 5

    # Each column indexes distinct entries by split in that one colour.
    # Zero skips a colour. The split can differ between columns of a row.
    covers = [
        [98, 74, 22, 70, 50, 0, 42, 0, 0, 98, 22, 26, 38, 0, 38],
        [0, 26, 26, 82, 98, 50, 0, 22, 26, 0, 0, 0, 26, 70, 0],
        [0, 50, 70, 98, 38, 70, 0, 0, 74, 26, 42, 82, 82, 0, 98],
        [0, 22, 50, 26, 82, 0, 82, 38, 0, 70, 98, 50, 74, 74, 50]]
    used = [{14} for _ in rows]
    costs = []
    for selection in covers:
        blocked = set()
        cost = 0
        for i, (row, a) in enumerate(zip(rows, selection, strict=True)):
            if not a:
                continue
            assert a in splits and a not in used[i] and entry(row, a)
            used[i].add(a)
            blocked.update(entry(row, a))
            cost += sum((e & 126) == e for e in row)
        assert all(blocked.intersection(p) for p in free)
        costs.append(cost)
    assert costs == [8, 7, 8, 9]
    print("layout counts", wins, "cover costs", costs)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    example()
    with tempfile.TemporaryDirectory() as temp:
        program = Path(temp) / "blockers"
        subprocess.run(["c++", "-std=c++20", "-O3", "-DWILD_PROFILE",
                        str(HERE / "completion.cpp"), "-o", program], check=True)
        with tempfile.TemporaryFile(mode="w+t") as leaves:
            subprocess.run([program], stdout=leaves, check=True)
            leaves.seek(0)
            blockers(leaves)
