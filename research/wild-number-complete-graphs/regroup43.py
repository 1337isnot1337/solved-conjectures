"""Score-43 blocker alternatives and a full example requiring regrouping."""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from anchor import EDGES, cuts
from completion import PARTS, TRIPLES, mask
from profile_prices import PARITY, SPECIAL, budget, family, group, placements, prices, profiles

HERE = Path(__file__).resolve().parent


def blockers(lines):
    """Classify price survivors outside the two direct cases of profile.md."""
    three = set()
    for outside, odd in PARITY.items():
        for r in TRIPLES:
            if r & outside:
                continue
            pair = 511 ^ outside ^ r
            for k in TRIPLES:
                if k & outside == k:
                    three.add(odd ^ family(lambda t: t in (r, k) or t & ~k == pair))
    assert len(three) == 5040 and len(SPECIAL) == 1260 and not three & SPECIAL

    rules = list(prices())
    tests = [placements(r) for r in rules]
    limits = {}
    direct = others = 0
    for p in profiles():
        key = group(p)
        h, j, x, y, _ = key
        if 36+h+3*j != 43 or 6+x-h-j < 4:
            continue
        if (h, j, x, y) in [(1, 2, 2, 1), (4, 1, 3, 2)]:
            direct += 1
            continue
        others += 1
        cap = [budget(r, p) for r in rules]
        assert limits.setdefault(key, cap) == cap
    assert (direct, others) == (5, 14)

    hits = {key: [0, 0, 0] for key in limits}
    leaves = 0
    for line in lines:
        if not line.startswith("leaf "):
            continue
        leaves += 1
        marks = int(line[5:], 2)
        if marks.bit_count() > 43:
            continue
        keep = list(limits)
        for i, table in enumerate(tests):
            if not keep:
                break
            cost = max((marks & a).bit_count() + 2*(marks & b).bit_count() for a, b in table)
            keep = [key for key in keep if cost <= limits[key][i]]
        if keep:
            alt = (any(marks & odd == odd for odd in PARITY.values()),
                   marks in SPECIAL, marks in three)
            assert sum(alt) == 1
            for key in keep:
                hits[key][alt.index(True)] += 1
    assert leaves == 176849 and hits == {
        (1, 2, 1, 0, 0): [2, 2, 1], (1, 2, 1, 0, 1): [2, 2, 1],
        (1, 2, 1, 1, 0): [4, 2, 0], (4, 1, 3, 0, 1): [2, 2, 1],
        (4, 1, 3, 1, 0): [4, 2, 0]}
    print(others, "profiles,", leaves, "leaves,", hits)


def example():
    """Compute cut prices and successes directly from the fifteen matchings."""
    source = (HERE / "WildRegroup43.lean").read_text(encoding="utf-8")
    data = source.split("def trap : Factorization := ", 1)[1].split("\n\n", 1)[0]
    rows = literal_eval(data)
    colours = {e: i for i, row in enumerate(rows, 1) for e in row}
    rooted, ordinary = cuts([colours[mask(e)] for e in EDGES])
    ext = [t << 7 for t in TRIPLES]
    doubles = [sum(e for e in row if e < 128) for row in rows if sum(e < 128 for e in row) == 2]
    h = sum(d & 1 for d in doubles)
    counts = {}
    scores = {}
    for a in (mask((1, i, j)) for i, j in combinations(range(2, 7), 2)):
        b = 126 ^ a
        if a in rooted or b in rooted:
            continue
        bad = mask(i for i, t in enumerate(ext) if t in rooted or
                   {a | t, b | t, 65408 ^ t} & ordinary)
        counts[a] = sum(not p & bad for p in PARTS)
        j = sum(not d & 1 and (d & a).bit_count() == 2 for d in doubles)
        scores[a] = 36+h+3*j
    assert scores == {14: 43, 26: 49, 38: 49, 42: 55, 82: 52, 98: 46}
    assert counts == {14: 0, 26: 20, 38: 29, 42: 16, 82: 25, 98: 26}

    def closed(row, s):
        return all(e & s in (0, e) for e in row)

    price = []
    for t in ext:
        price.append(sum(10*(closed(row, t | 1) + closed(row, 65408 ^ t)) +
                         sum(closed(row, t | mask(a)) for a in combinations(range(1, 7), 3))
                         for row in rows))
    least = min(sum(q for i, q in enumerate(price) if p >> i & 1) for p in PARTS)
    print("trap", counts, "minimum cut price", least)
    assert least == 6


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
