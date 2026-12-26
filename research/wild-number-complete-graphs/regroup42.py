"""Price replay at scores 40–42 and direct checks on the two full examples."""
from ast import literal_eval
from collections import Counter
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile

from anchor import EDGES, cuts
from completion import PARTS, TRIPLES, mask
from profile_prices import PARITY, budget, group, placements, prices, profiles

HERE = Path(__file__).resolve().parent


def blockers(lines):
    """Reuse the thirteen local prices for k >= 4, h >= 3, 40 <= score <= 42."""
    rules = list(prices())
    tests = [placements(r) for r in rules]
    limits = {}
    counts = Counter()
    for p in profiles():
        key = group(p)
        h, j, x, _, _ = key
        if h >= 3 and 40 <= 36+h+3*j <= 42 and 6+x-h-j >= 4:
            cap = [budget(r, p) for r in rules]
            assert limits.setdefault(key, cap) == cap
            counts[h] += 1
    assert counts == {3: 20, 4: 21, 5: 12, 6: 4} and len(limits) == 16
    hits = Counter()
    leaves = 0
    for line in lines:
        if not line.startswith("leaf "):
            continue
        leaves += 1
        family = int(line[5:], 2)
        n = family.bit_count()
        keep = [key for key in limits if n <= 36+key[0]+3*key[1]]
        for i, table in enumerate(tests):
            if not keep:
                break
            cost = max((family & a).bit_count() + 2*(family & b).bit_count() for a, b in table)
            keep = [key for key in keep if cost <= limits[key][i]]
        if keep:
            assert any(family & odd == odd for odd in PARITY.values())
            hits.update(keep)
    assert leaves == 176849 and hits == {(3, 1, 2, 0, 0): 2, (3, 1, 2, 0, 1): 2}
    print(sum(counts.values()), "profiles,", leaves, "leaves,", dict(hits))


def example(name, expected):
    """Count all successful completions by the closed-set definition."""
    source = (HERE / "WildRegroup42.lean").read_text(encoding="utf-8")
    data = source.split(f"def {name} : Factorization := ", 1)[1].split("\n\n", 1)[0]
    rows = literal_eval(data)
    colours = {e: i for i, row in enumerate(rows, 1) for e in row}
    rooted, ordinary = cuts([colours[mask(e)] for e in EDGES])
    ext = [t << 7 for t in TRIPLES]
    counts = {}
    for a in (mask((1, i, j)) for i, j in combinations(range(2, 7), 2)):
        b = 126 ^ a
        if a in rooted or b in rooted:
            continue
        bad = mask(i for i, t in enumerate(ext) if t in rooted or
                   {a | t, b | t, 65408 ^ t} & ordinary)
        counts[a] = sum(not p & bad for p in PARTS)
        if a == 14:
            odd = mask(i for i, t in enumerate(TRIPLES) if (t & 31).bit_count() % 2)
            assert bad.bit_count() == 42 and bad & odd == odd
    assert len(counts) == 7 and counts[14] == 0 and counts[22] == expected
    print(name, counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    example("separate", 37)
    example("crossing", 29)
    with tempfile.TemporaryDirectory() as temp:
        program = Path(temp) / "blockers"
        subprocess.run(["c++", "-std=c++20", "-O3", "-DWILD_PROFILE",
                        str(HERE / "completion.cpp"), "-o", program], check=True)
        with tempfile.TemporaryFile(mode="w+t") as leaves:
            subprocess.run([program], stdout=leaves, check=True)
            leaves.seek(0)
            blockers(leaves)
