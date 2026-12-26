"""Check the two remaining scores with four unbalanced doubles. See regroup46.md."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import subprocess
import tempfile

from profile_prices import KINDS, PARITY, TRIPLES, budget, group, masks, placements, prices, profiles


HERE = Path(__file__).resolve().parent
# Toggle the listed triples in the family meeting 01234 oddly.
T45 = [
    "",
    "012 345 346 347 567",
    "012 345 346 347 348",
    "012 345 346 567 568",
    "015 025 125 016 026 126 017 027 127 358 458 368 468 378 478",
    "012 013 245 345 246 346 567 568",
    "012 034 125 345 126 346 567 568",
    "015 025 125 016 026 126 378 478",
    "015 025 035 016 026 036 478",
    "015 025 135 016 126 036 478",
    "012 034 125 345 126 346 127 347 567",
    "012 013 234 015 245 345 016 246 346 567 568",
    "015 025 125 035 045 016 026 017 027 368 468 378 478",
]
T46 = [
    T45[0],
    "012 013 014 235 245 345 236 246 346 237 247 347 567 058 158 068 168 078 178",
    T45[1],
    T45[2],
    T45[3],
    T45[4],
    "012 035 045 345 036 046 346 037 047 347 348 158 258 168 268 178 278",
    T45[5],
    T45[6],
    T45[7],
    "015 025 125 035 016 026 478",
    T45[8],
    "015 025 135 235 126 036 478",
    T45[9],
    "012 013 245 345 246 346 247 347 567",
    T45[10],
    "015 025 125 035 135 016 017 468 478",
    "015 025 125 035 045 016 026 378 478",
    "012 035 045 345 036 046 346 347 567 178 278",
    "012 035 045 345 036 046 346 347 348 178 278",
    "012 015 025 125 345 016 026 126 346 017 027 127 348 358 458 368 468 568 378 478",
    "012 015 025 125 345 016 026 126 017 027 127 348 358 458 368 468 568 378 478 578",
    "012 013 014 015 025 125 035 135 235 236 246 346 237 247 347 467 567 058 158 468 "
    "478 678",
    "012 034 015 025 125 345 016 026 126 346 017 027 127 128 348 358 458 368 468 568 "
    "378 478",
    "012 013 023 123 015 025 125 035 135 235 016 026 126 036 136 236 056 156 256 356 "
    "047 147 247 347 457 467 048 148 248 348 458 468 078 178 278 378 578 678",
]
PATTERNS = {45: T45, 46: T46}
ROWS = {(0, 3, 1, 0, 1): ("CDDDDDDJO", 1), (3, 2, 3, 0, 1): ("DDDDDJOOO", 2),
        (3, 2, 3, 2, 0): ("DDDDDDOOO", 3), (1, 3, 2, 0, 1): ("DDDDDDJOO", 1)}
INDEX = {t: i for i, t in enumerate(TRIPLES)}
SEVEN = [sum(1 << i for i, t in enumerate(TRIPLES) if t & s == t) for s in masks(7)]


def relabel(t, image):
    return sum(1 << image[i] for i in range(9) if t >> i & 1)


def toggled(words):
    triples = [sum(1 << int(c) for c in w) for w in words.split()]
    assert all(t in INDEX for t in triples) and len(set(triples)) == len(triples)
    return triples


def catalogue():
    """Transport each target by every permutation preserving 01234."""
    images = []
    for a in permutations(range(5)):
        for b in permutations(range(5, 9)):
            images.append({t: 1 << INDEX[relabel(t, a+b)] for t in TRIPLES})
    table = {}
    for score, patterns in PATTERNS.items():
        table[score] = []
        for words in patterns:
            triples = toggled(words)
            table[score].append({PARITY[480] ^ sum(g[t] for t in triples) for g in images})
    return table


def classify(marks, table):
    """Only a witness of containment is needed. Ties can be broken arbitrarily."""
    if any(marks & m == m for m in SEVEN):
        return "Seven"
    outside = max(PARITY, key=lambda l: (marks & PARITY[l]).bit_count())
    order = sorted(range(9), key=lambda j: bool(outside >> j & 1))
    image = [order.index(i) for i in range(9)]
    moved = sum(1 << INDEX[relabel(t, image)] for i, t in enumerate(TRIPLES) if marks >> i & 1)
    for i, orbit in enumerate(table):
        if any(moved & m == m for m in orbit):
            return i
    raise AssertionError("unclassified blocker")


def blockers(lines):
    rules = list(prices())
    tests = [placements(rule) for rule in rules]
    tables = catalogue()
    caps, scores = {}, {}
    profiles_seen = Counter()
    for p in profiles():
        key = group(p)
        h, j, x, y, _ = key
        s = 36 + h + 3*j
        if s < 45 or 6+x-h-j < 4:
            continue
        row = "".join(sorted(k*n for k, n in zip(KINDS[:8], p[:8])))
        assert row == ROWS[key][0] and s in (45, 46)
        assert p[8]+p[11] == 6-h and p[9]+p[13] == h-y and p[10]+p[12] == y
        assert sum(dict(O=1, C=0, D=2, J=4)[k] for k in row) + 2*y == s-28+y
        profiles_seen[key] += 1
        scores[key] = s
        bound = [budget(rule, p) for rule in rules]
        assert caps.setdefault(key, bound) == bound
    assert profiles_seen == {k: n for k, (_, n) in ROWS.items()}
    count = 0
    hits = {k: Counter() for k in caps}
    for line in lines:
        if not line.startswith("leaf "):
            continue
        count += 1
        m = int(line[5:], 2)
        keep = [k for k in caps if m.bit_count() <= scores[k]]
        for i, test in enumerate(tests):
            if not keep:
                break
            charge = max((m & a).bit_count() + 2*(m & b).bit_count() for a, b in test)
            keep = [k for k in keep if charge <= caps[k][i]]
        for k in keep:
            hits[k][classify(m, tables[scores[k]])] += 1
    assert count == 327704 and sum(h["Seven"] for h in hits.values()) == 2
    print("profiles", sum(profiles_seen.values()), "leaves", count)
    for k in ROWS:
        print(k, hits[k].total(), "Seven", hits[k]["Seven"])
        if hits[k]["Seven"]:
            assert scores[k] == 46
    return [hits[k].total() for k in ROWS]


def records():
    """Adjacent swaps preserving the target and the five-set generate each cell."""
    for score, patterns in PATTERNS.items():
        for i, words in enumerate(patterns):
            triples = set(toggled(words))
            cells = ""
            for j in range(8):
                image = list(range(9))
                image[j], image[j+1] = j+1, j
                if j == 4 or {relabel(t, image) for t in triples} != triples:
                    cells += str(j+1)
            name = ("A" if score == 45 else "B") + str(i)
            yield f"{score} {name} {cells}9 {len(triples)} {words}\n"


def check_counts(output):
    """Require every target in every row, and no unresolved assignments."""
    expected = {(f"A{i}", row) for i in range(len(T45)) for row, _ in list(ROWS.values())[:3]}
    expected |= {(f"B{i}", "DDDDDDJOO") for i in range(len(T46))}
    totals = {row: [0, 0] for row, _ in ROWS.values()}
    for line in output.splitlines():
        tag, row, partial, complete, *rest = line.split()
        expected.remove((tag, row))
        assert rest == ["0", "0", "0"]
        totals[row][0] += int(partial)
        totals[row][1] += int(complete)
    assert not expected
    print("assignments", totals)
    assert totals == {"CDDDDDDJO": [2974834, 10161817], "DDDDDJOOO": [25076379, 11469704],
                      "DDDDDDOOO": [24073972, 1076089], "DDDDDDJOO": [21896915, 113926929]}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    with tempfile.TemporaryDirectory() as temp:
        leaves = Path(temp) / "leaves"
        solver = Path(temp) / "solver"
        compile_cpp = ["c++", "-std=c++20", "-O3", "-march=native"]
        subprocess.run([*compile_cpp, "-DWILD_PROFILE_46", str(HERE / "completion.cpp"),
                        "-o", leaves], check=True)
        with tempfile.TemporaryFile(mode="w+t") as stream:
            subprocess.run([leaves], stdout=stream, check=True)
            stream.seek(0)
            assert blockers(stream) == [169, 162, 118, 578]
        subprocess.run([*compile_cpp, str(HERE / "regroup44.cpp"), "-o", solver], check=True)
        result = subprocess.run([solver, "--higher"], input="".join(records()), check=True,
                                text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="")
        check_counts(result.stdout)
