"""Check the score bounds for every prescribed root at order 15 (Python 3.10+)."""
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
    assert len(potential) == 132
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
    assert all(x in layer and 83978 == v <= layer[x] for x, v in potential.items())
    lower = min(layer.values())
    assert steps == 6201 and len(layer) == 304
    assert lower == 83978 and 3003 * lower > 25 * SCALE
    print(steps, "transitions, minimum", lower, "at least 26 incidences")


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
    """Use up to one blank per absent colour, ignoring its name."""
    ends = [a | b for a, b in pattern]
    choices = [[e for e in singles if not e & (1 << i)] for i in OLD]
    used = set()
    assignment = []

    def visit(i, blanks):
        if i == 6:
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
    last_rows = []
    for pattern in (((3, 12),), ((6, 24),), ()):
        singles = set(EDGES) - set(sum(pattern, ()))
        last_rows.append(0)
        for score, unused, slots in extensions(pattern, singles):
            last_rows[-1] += score > 44
            if not pattern:
                assert score <= 45
            elif not unused:
                assert score <= 46
            if pattern and score >= 46:
                if pattern[0] == (3, 12):
                    assert unused or (1, 9) in slots or (3, 48) in slots
                else:
                    # The sixteen slots of WildExtensions.ordinary45.
                    paid = sum((i in (0, 5) and e & 33 != 0) or
                               (i in (1, 2, 3, 4) and e & 33 == 0) for i, e in slots)
                    assert unused + paid >= 3
    prices = local_table()
    representatives(prices)
    total = expensive = 0
    counts, at44 = [], []
    for pattern, (threshold, missing, charges) in prices.items():
        singles = set(EDGES) - set(sum(pattern, ()))
        charge = {(i, e): w for i, e, w in charges}
        assert len(charge) == len(charges) and missing >= 0 and threshold > 0
        assert all(i in OLD and e in singles and not e & (1 << i) and w > 0
                   for (i, e), w in charge.items())
        budget = 8 * missing + sum(charge.values())
        assert budget < 6 * threshold
        if all(not (a | b) & 1 for a, b in pattern):
            assert budget < 5 * threshold
        stars = above44 = 0
        for score, unused, slots in extensions(pattern, singles):
            total += 1
            if score > 44:
                above44 += 1 if unused == 2 else 2
            if score >= 46:
                stars += 1 if unused == 2 else 2
            if score >= 47:
                expensive += 1
                assert unused * missing + sum(charge.get(p, 0) for p in slots) >= threshold
        counts.append(stars)
        at44.append(above44)
    at44.extend(last_rows)
    assert at44 == [5544, 7438, 8184, 6944, 12182, 7340, 8870, 8165, 6006, 3412, 15801,
                    5480, 6104, 360]
    print(sum(at44), "labelled stars avoiding 44")
    assert counts == [2098, 3113, 3429, 2826, 4460, 2462, 3854, 2751, 1850, 820, 4452]
    print(sum(counts), "labelled stars avoiding 45")
    assert total == 1_147_458 and expensive == 4364
    print(len(prices), "patterns,", total, "extensions,", expensive, "above 46")


def cut_table():
    """Relabel the sufficient conditions of WildCuts.lean."""
    result = {}
    for es, blocks in [((3, 5, 9), ()), ((3, 5, 10), ()), ((3, 5, 24), ()), ((3, 12, 48), ()),
                       ((3, 5, 6, 24, 40), (7,)), ((3, 5, 9, 18, 34), (7, 11, 13, 19, 35)),
                       ((3, 5, 6, 9, 17, 40, 48), ())]:
        for perm in permutations(OLD):
            def image(e):
                return sum(1 << perm[j] for j in OLD if e & (1 << j))
            key = frozenset(image(e) for e in es)
            result.setdefault(key, set()).update(min(image(b), 63 ^ image(b)) for b in blocks)
    return result


def cut_test(points, doubles, colours, table):
    """Check the single-edge pattern using the original colours of the graph."""
    left = frozenset((1 << i) | (1 << j) for i, j in combinations(OLD, 2)
                     if colours[points[i], points[j]] not in doubles
                     or doubles[colours[points[i], points[j]]] & 1)
    if left not in table:
        return False
    if len(left) != 5:
        return True
    blocked, = (e for e in doubles.values() if e & 1)
    b = sum(1 << i for i, v in enumerate(points) if blocked & (1 << v))
    return min(b, 63 ^ b) in table[left]


def check_examples():
    """Compare the formula with direct counts of blocked triples, with multiplicity."""
    from collections import Counter
    from anchor import EDGES as graph_edges, FULL, POINTS, cuts, examples

    table = cut_table()
    for name, colours in examples():
        cuts(colours)  # Validate the one-factorization.
        factors = [[] for _ in POINTS]
        for (i, j), c in zip(graph_edges, colours, strict=True):
            factors[c - 1].append((1 << i) | (1 << j))
        closed = Counter(sum(es) for factor in factors for n in (2, 3)
                         for es in combinations(factor, n))

        def doubles(s):
            ds = {}
            for c, factor in enumerate(factors, 1):
                inside = [e for e in factor if e & s == e]
                if len(inside) >= 3:
                    return None
                if len(inside) == 2:
                    ds[c] = sum(inside)
            return ds

        good, better = set(), set()
        passed = Counter()
        lookup = dict(zip(graph_edges, colours, strict=True))
        for points in combinations(POINTS, 6):
            s = sum(1 << i for i in points)
            ds = doubles(1 | s)
            if ds is None:
                continue
            w = FULL ^ s
            outside = [sum(1 << i for i in t)
                       for t in combinations([j for j in POINTS if w & (1 << j)], 3)]
            common = sum(closed[1 | t] + closed[w ^ t] for t in outside)
            h = sum(e & 1 for e in ds.values())
            best = 100
            for i, j in combinations(points[1:], 2):
                a = (1 << points[0]) | (1 << i) | (1 << j)
                b = s ^ a
                if closed[1 | a] or closed[1 | b]:
                    continue
                direct = common + sum(closed[a | t] + closed[b | t] for t in outside)
                j2 = sum(not e & 1 and (e & a).bit_count() == 2 for e in ds.values())
                assert direct == 36 + h + 3 * j2
                best = min(best, direct)
            if best <= 46:
                good.add(s)
            if best <= 45:
                better.add(s)
            if len(ds) == 6 and h <= 2 and cut_test(points, ds, lookup, table):
                assert best <= (42, 40, 41)[h]
                passed[h] += 1
        mass = 0
        fees = Counter()
        for points in combinations(POINTS, 5):
            core = sum(1 << i for i in points)
            ds = doubles(1 | core)
            if ds is None:
                continue
            weight = {0: 10, 1: 4, 2: 1}.get(len(ds), 0)
            mass += weight
            if weight:
                fee = 1 if len(ds) == 2 and all(not e & 1 for e in ds.values()) else 2
                starts = [core | (1 << i) for i in POINTS if i not in points]
                assert fee * sum(s in good for s in starts) >= 2 * weight
                for s in starts:
                    if s in good:
                        fees[s] += fee
                assert any((core & s).bit_count() >= 4 for s in better)
        assert max(fees.values()) <= 10 and mass >= 26 and len(good) >= 6 and better
        print(name, "weight", mass, "at 45/46", len(better), len(good),
              "cut tests by h", [passed[i] for i in range(3)])


def check_completions():
    """Realize all three cut tests in Boruszewski's completed score-40 example."""
    from anchor import EDGES as graph_edges, cuts, examples

    colours = dict(zip(graph_edges, dict(examples())["Sharp40"], strict=True))
    table = cut_table()
    # Root and ordinary set in the original labels. None of these sets contains 0.
    for z, points, target in [(12, (3, 4, 7, 8, 9, 15), 40),
                              (14, (4, 6, 7, 8, 12, 15), 41),
                              (8, (3, 4, 6, 12, 14, 15), 42)]:
        relabel = {0: z, z: 0}
        cs = [colours[tuple(sorted((relabel.get(i, i), relabel.get(j, j))))]
              for i, j in graph_edges]
        rooted, ordinary = cuts(cs)
        lookup = dict(zip(graph_edges, cs, strict=True))
        inside = {c: 0 for c in range(1, 16)}
        for i, j in combinations((0, *points), 2):
            inside[lookup[i, j]] |= (1 << i) | (1 << j)
        assert all(m.bit_count() in (2, 4) for m in inside.values())
        ds = {c: m for c, m in inside.items() if m.bit_count() == 4}
        assert cut_test(points, ds, lookup, table)
        h = sum(m & 1 for m in ds.values())

        def triples(vertices):
            return [sum(1 << i for i in p) for p in combinations(vertices, 3)]

        outside = triples(i for i in range(1, 16) if i not in points)
        partitions = [(x, y, z) for x, y, z in combinations(outside, 3)
                      if not (x & y or y & z or x & z)]
        assert len(partitions) == 280
        best, wins = 100, 0
        for a, b in combinations(triples(points), 2):
            if a & b or a in rooted or b in rooted:
                continue
            j = sum(not m & 1 and (m & a).bit_count() == 2 for m in ds.values())
            best = min(best, 36 + h + 3*j)
            for rest in partitions:
                parts = (a, b, *rest)
                if all(t not in rooted for t in rest) and all(
                        x | y not in ordinary for x, y in combinations(parts, 2)):
                    wins += 1
        assert best == target and wins > 0
        print("Sharp40 root", z, "minimum", best, "successful partitions", wins)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable certificate checks.")
    check_paths()
    check_extensions()
    check_examples()
    check_completions()
