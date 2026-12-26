"""Check the simultaneous completion tests on actual factorizations (Python 3.10+)."""
from collections import Counter
from itertools import combinations
from json import JSONDecoder
from pathlib import Path
from typing import NamedTuple

from anchor import EDGES, FULL, POINTS, cuts, examples
from completion import PARTS, TRIPLES, mask, statistics, subsets


def switched(steps):
    colours = dict(examples())["Sharp40"]
    for a, b, s in steps:
        colours = [a+b-c if c in (a, b) and mask(e) & s == mask(e) else c
                   for c, e in zip(colours, EDGES, strict=True)]
    return colours


def variants():
    # The same alternating-cycle masks as in WildTraps.lean.
    moves = {
        43: [(3, 11, 48479), (5, 11, 62935)],
        44: [(2, 3, 2334), (2, 7, 64681), (2, 5, 56259), (2, 11, 54731), (7, 8, 2122)],
        45: [(2, 3, 2334), (2, 7, 64681), (7, 9, 65197), (3, 7, 65251), (2, 15, 8482)],
    }
    yield from examples()
    for score, steps in moves.items():
        yield score, switched(steps)


class Split(NamedTuple):
    side: int
    bound: int
    score: int
    b: int
    d: int
    p: int
    y: int
    wins: int


def groups(colours):
    cuts(colours)  # Check all fifteen perfect matchings on the full graph.
    factors = [[] for _ in POINTS]
    for e, c in zip(EDGES, colours, strict=True):
        factors[c-1].append(mask(e))
    closed = Counter(sum(es) for f in factors for k in (2, 3) for es in combinations(f, k))
    for points in combinations(POINTS, 6):
        core = mask(points) | 1
        inside = [[e for e in f if e & core == e] for f in factors]
        if any(len(es) > 2 for es in inside):
            continue
        pairs = [es for es in inside if len(es) == 2]
        chords = [e for es in pairs if sum(es) & 1 for e in es if not e & 1]
        ordinary = [sum(es) for es in pairs if not sum(es) & 1]
        w = FULL ^ (core - 1)
        triples = subsets([i for i in POINTS if w >> i & 1], 3)
        rows = []
        for i, j in combinations(points[1:], 2):
            a = mask((points[0], i, j))
            b = core ^ a ^ 1
            if closed[a | 1] or closed[b | 1]:
                continue
            r = sum(e & a in (0, e) for e in chords)
            u = sum((e & a).bit_count() != 2 for e in ordinary)
            score = 36 + len(chords) + 3*(len(ordinary)-u)
            counts = [closed[1 | t] + closed[a | t] + closed[b | t] + closed[w ^ t]
                      for t in triples]
            assert sum(counts) == score
            marked = mask(k for k, count in enumerate(counts) if count)
            size, degree, _, parity, seven = statistics(marked)
            bound = 24 + 2*r - u
            assert degree <= bound and r + u <= 6
            wins = sum(not marked & p for p in PARTS)
            rows.append(Split(a, bound, score, size, degree, parity, seven, wins))
        assert len(rows) >= 10 - len(chords)
        if any(x.score == 43 for x in rows):
            assert any(x.score <= 46 and x.d <= 27 for x in rows)
        yield core, rows


def test(rows, k):
    start = min(x.score for x in rows)
    ceiling = 46 if start == 43 and k == 0 else start + 6 + 3*k
    low = [x for x in rows if x.score <= ceiling]
    good = [x for x in low if x.d <= 27-k]
    assert good
    if all(x.b <= 45-k and x.p <= 29-k and x.y <= 23-k for x in low):
        assert all(x.wins > k for x in good)
        return True
    return False


def survey(colours, trap):
    total = hard = first = second = 0
    seen = False
    for core, rows in groups(colours):
        total += 1
        hard += all(x.bound >= 27 for x in rows)
        one, two = test(rows, 0), test(rows, 1)
        first += one
        second += two
        if trap and core == 127:
            start = next(x for x in rows if x.side == 14)
            assert (start.score, start.d, start.wins) == (trap, 28, 0)
            assert one
            seen = True
    assert seen == bool(trap)
    return total, hard, first, second


def sharp(name, expected):
    # The two factorization arrays in the Lean certificate are also JSON.
    text = Path(__file__).with_name("WildRegroup.lean").read_text(encoding="utf-8")
    array = text.split(f"def {name} : List (List Nat) :=", 1)[1].lstrip()
    factors, _ = JSONDecoder().raw_decode(array)
    colour = {e: i for i, f in enumerate(factors, 1) for e in f}
    assert len(colour) == 120
    core, rows = next(groups([colour[mask(e)] for e in EDGES]))
    assert core == 127 and len(rows) == 5
    assert [(x.side, x.score, x.d, x.wins) for x in rows] == expected
    assert test(rows, 0)
    print(name, *expected)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O for certificate checks.")
    odd = mask(i for i, t in enumerate(TRIPLES) if (t & 7).bit_count() % 2)
    assert statistics(odd) == (46, 16, 24, 24, 20)
    assert all(part & odd for part in PARTS)
    sharp("full", [(14, 44, 28, 0), (22, 50, 17, 34), (38, 50, 18, 29),
                   (82, 50, 19, 38), (98, 50, 17, 40)])
    sharp("near", [(14, 44, 27, 6), (22, 53, 20, 23), (70, 53, 18, 26),
                   (26, 53, 21, 19), (74, 53, 19, 26)])
    low = switched([(7, 9, 65197), (3, 11, 17056), (12, 11, 19185), (5, 3, 2600)])
    core, rows = next(groups(low))
    assert core == 127 and test(rows, 0)
    assert sorted((x.score, x.wins) for x in rows) == [
        (43, 0), (46, 29), (46, 30), (46, 31), (49, 37), (49, 39)]
    expected = {
        "binary": (1960, 280, 1960, 1960),
        "cyclic": (2010, 0, 1470, 630),
        "Sharp40": (2118, 10, 2072, 1773),
        43: (2109, 10, 2064, 1725),
        44: (2148, 11, 2111, 1847),
        45: (2161, 9, 2130, 1858),
    }
    for label, colours in variants():
        score = label if isinstance(label, int) else 40 if label == "Sharp40" else None
        result = survey(colours, score)
        assert result == expected.pop(label)
        print(label, *result)
    assert not expected
