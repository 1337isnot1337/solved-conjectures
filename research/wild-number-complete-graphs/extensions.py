"""Check the score-46 bound for every prescribed root at order 15 (Python 3.10+)."""
import re
from ast import literal_eval
from itertools import combinations, permutations
from pathlib import Path

from start import gain, moves

SCALE = 10_000_000
FOLDER = Path(__file__).parent


def growth_table():
    """Read the 7 counts, potential and two 8-vectors for each Lean entry."""
    source = (FOLDER / "WildGrowth.lean").read_text(encoding="utf-8")
    table = source.split("def entries : List Entry := [", 1)[1].split("]", 1)[0]
    potential, prices = {}, {}
    for row in re.findall(r"⟨⟨(.*?)⟩⟩", table, re.S):
        numbers = tuple(map(int, re.findall(r"-?\d+", row)))
        x = numbers[:7]
        assert len(numbers) == 24 and x not in potential
        potential[x] = numbers[7]
        prices["+", x] = numbers[8:16]
        prices["-", x] = numbers[16:]
    assert len(potential) == 130
    return potential, prices


def check_paths():
    """The reward is at size five. The last step still carries centred prices."""
    potential, prices = growth_table()
    layer = {(15, 0, 0, 0, 0, 0, 0): 0}
    steps = 0
    for k in range(6):
        after = {}
        for x, cost in layer.items():
            assert potential.pop(x) == cost
            for y, move in moves(x):
                steps += 1
                value = cost + gain(prices, x, y, move)
                if k == 4 and y[3] == y[6] == 0:
                    value += SCALE * {0: 10, 1: 4, 2: 1}.get(y[2] + y[5], 0)
                if y not in after or value < after[y]:
                    after[y] = value
        layer = after
    assert all(x in layer and 80777 == v <= layer[x] for x, v in potential.items())
    lower = min(layer.values())
    assert steps == 6201 and len(layer) == 304
    assert lower == 80777 and 3003 * lower > 24 * SCALE
    print(steps, "transitions, minimum", lower, "at least 25 incidences")


# The root is point 0. Points 1,...,5 are old, point 6 is new.
# Edges are bit masks. Each entry pairs two old edges of the same colour.
def local_table():
    """Read both old doubles, threshold, unused-colour price and slot fees."""
    source = (FOLDER / "WildExtensions.lean").read_text(encoding="utf-8")
    rows = re.findall(r"def row\d+ : Row := ⟨(.*?)⟩", source, re.S)
    prices = {}
    for row in rows:
        a, b, t, q, fees = literal_eval("(" + row + ")")
        assert (a, b) not in prices
        prices[a, b] = t, q, fees
    assert len(prices) == 11
    return prices


OLD = tuple(range(6))
EDGES = sorted((1 << i) | (1 << j) for i, j in combinations(OLD, 2))
HALVES = tuple(sum(1 << i for i in group) for group in combinations(range(1, 6), 3))
# Each split has a unique side not containing point 6.


def representatives(prices):
    """Check all patterns up to permutations fixing the root."""
    doubles = [(a, b) for a, b in combinations(EDGES, 2) if not a & b]
    pending = {p for p in combinations(doubles, 2) if len(set(sum(p, ()))) == 4}
    assert len(pending) == 765
    for pattern in prices:
        assert pattern in pending
        for perm in permutations(range(1, 6)):
            def relabel(e):
                return sum(1 << j for i, j in enumerate((0, *perm)) if e & (1 << i))
            image = tuple(sorted(tuple(sorted(map(relabel, pair))) for pair in pattern))
            pending.discard(image)
    assert not pending


def best_score(endpoints):
    """Directly check each of the ten splits, using endpoints of the doubles."""
    rooted = [u ^ 1 for u in endpoints if u & 1]
    ordinary = [u for u in endpoints if not u & 1]
    return min(36 + len(rooted) + 3 * sum((u & a).bit_count() == 2 for u in ordinary)
               for a in HALVES if a not in rooted and (126 ^ a) not in rooted)


def extensions(pattern, singles):
    """Use all absent colours if there are fewer than two."""
    ends = [a | b for a, b in pattern]
    choices = [[e for e in singles if not e & (1 << i)] for i in OLD]
    used = set()
    assignment = []

    def visit(i, blanks):
        if i == 6:
            if len(pattern) == 2 or blanks == len(pattern):
                yield best_score(ends), len(pattern) - blanks, tuple(assignment)
            return
        if blanks < len(pattern):
            yield from visit(i + 1, blanks + 1)
        for e in choices[i]:
            if e in used:
                continue
            used.add(e)
            assignment.append((i, e))
            ends.append(e | (1 << i) | 64)
            yield from visit(i + 1, blanks)
            ends.pop()
            assignment.pop()
            used.remove(e)

    yield from visit(0, 0)


def check_extensions():
    for pattern in ((), ((3, 12),), ((6, 24),)):
        singles = set(EDGES) - set(sum(pattern, ()))
        assert max(score for score, _, _ in extensions(pattern, singles)) <= 46
    prices = local_table()
    representatives(prices)
    total = expensive = 0
    for pattern, (threshold, missing, charges) in prices.items():
        singles = set(EDGES) - set(sum(pattern, ()))
        charge = {(i, e): w for i, e, w in charges}
        assert len(charge) == len(charges) and missing >= 0 and threshold > 0
        assert all(i in OLD and e in singles and not e & (1 << i) and w > 0
                   for (i, e), w in charge.items())
        budget = 8 * missing + sum(charge.values())
        assert budget < 6 * threshold
        for score, unused, slots in extensions(pattern, singles):
            total += 1
            if score >= 47:
                expensive += 1
                assert unused * missing + sum(charge.get(p, 0) for p in slots) >= threshold
    assert total == 1_147_458 and expensive == 4364
    print(len(prices), "patterns,", total, "extensions,", expensive, "above 46")


def check_examples():
    """Compare the formula with direct counts of blocked triples, with multiplicity."""
    from collections import Counter
    from anchor import EDGES as graph_edges, FULL, POINTS, cuts, examples

    for name, colours in examples():
        cuts(colours)  # Validate the one-factorization.
        factors = [[] for _ in POINTS]
        for (i, j), c in zip(graph_edges, colours, strict=True):
            factors[c - 1].append((1 << i) | (1 << j))
        closed = Counter(sum(es) for factor in factors for n in (2, 3)
                         for es in combinations(factor, n))

        def doubles(s):
            ds = []
            for factor in factors:
                inside = [e for e in factor if e & s == e]
                if len(inside) >= 3:
                    return None
                if len(inside) == 2:
                    ds.append(sum(inside))
            return ds

        good = set()
        for points in combinations(POINTS, 6):
            s = sum(1 << i for i in points)
            ds = doubles(1 | s)
            if ds is None:
                continue
            w = FULL ^ s
            outside = [sum(1 << i for i in t)
                       for t in combinations([j for j in POINTS if w & (1 << j)], 3)]
            common = sum(closed[1 | t] + closed[w ^ t] for t in outside)
            for i, j in combinations(points[1:], 2):
                a = (1 << points[0]) | (1 << i) | (1 << j)
                b = s ^ a
                if closed[1 | a] or closed[1 | b]:
                    continue
                direct = common + sum(closed[a | t] + closed[b | t] for t in outside)
                h = sum(e & 1 for e in ds)
                j2 = sum(not e & 1 and (e & a).bit_count() == 2 for e in ds)
                assert direct == 36 + h + 3 * j2
                if direct <= 46:
                    good.add(s)
        mass = 0
        for points in combinations(POINTS, 5):
            core = sum(1 << i for i in points)
            ds = doubles(1 | core)
            if ds is None:
                continue
            weight = {0: 10, 1: 4, 2: 1}.get(len(ds), 0)
            mass += weight
            assert sum((core | (1 << i)) in good for i in POINTS if i not in points) >= weight
        assert mass >= 25 and len(good) >= 5
        print(name, "weight", mass, "qualifying six-sets", len(good))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    check_paths()
    check_extensions()
    check_examples()
