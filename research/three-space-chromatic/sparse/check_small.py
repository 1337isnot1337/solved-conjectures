"""Exhaustive small tests of the cost inequalities using unordered edges.

Run with Python 3.10 or later. The example is a regular pentagon of side one.
Edges and vertex sets are bit masks. Colour zero means uncoloured.
"""

from fractions import Fraction
from itertools import combinations, product


N = 5
EDGES = tuple(combinations(range(N), 2))
SETS = range(1 << N)
FULL = (1 << N) - 1
RATES = (1, 2, 3, 5)


def vertices(s):
    return [i for i in range(N) if s & (1 << i)]


def edge(x, y):
    return 1 << EDGES.index((min(x, y), max(x, y)))


def colourings(k):
    """Tabulate the holes and same-colour pairs before choosing a graph."""
    rows = []
    for s in SETS:
        row = []
        for values in product(range(k + 1), repeat=s.bit_count()):
            col = dict(zip(vertices(s), values))
            pairs = sum(
                1 << i
                for i, (x, y) in enumerate(EDGES)
                if col.get(x) and col.get(x) == col.get(y)
            )
            row.append((values.count(0), pairs))
        rows.append(row)
    return rows


def check(k):
    data = colourings(k)
    pentagon = sum(edge(x, (x + 1) % N) for x in range(N))
    cuts = [
        [(edge(x, y), y) for x in vertices(s) for y in vertices(FULL ^ s)] for s in SETS
    ]
    thinnings = joins = 0
    for graph in range(1 << len(EDGES)):
        # Maximize the domain of a proper colouring independently of the cost.
        proper = [
            s
            for s in SETS
            if any(h == 0 and not (graph & pairs) for h, pairs in data[s])
        ]
        omitted = [
            s.bit_count() - max(a.bit_count() for a in proper if a & s == a)
            for s in SETS
        ]
        boundaries = [[y for bit, y in cut if bit & graph] for cut in cuts]
        for t in RATES:
            # costs[s] = t W_{k,t}(s), with one charge per unordered edge.
            costs = [
                min(t * h + (graph & pairs).bit_count() for h, pairs in row)
                for row in data
            ]
            if t == 1 and costs != omitted:
                raise AssertionError(("repair", graph, k))
            # (t-1)^(N-|s|) assignments have exactly s in the chosen label.
            weighted = sum((t - 1) ** (N - s.bit_count()) * omitted[s] for s in SETS)
            if t * t * weighted > t**N * costs[FULL]:
                raise AssertionError(("thinning", graph, k, t))
            thinnings += 1
            for s, outside in enumerate(boundaries):
                bound = min(len(outside), t * len(set(outside)))
                if costs[FULL] > costs[s] + costs[FULL ^ s] + bound:
                    raise AssertionError(("pasting", graph, k, t, s))
                joins += 1
            if graph == pentagon:
                price = Fraction(costs[FULL], t)
                print(f"C5: k={k}, t={t}, minimum={price}")
    print(f"k={k}: {1 << len(EDGES)} graphs, {thinnings} thinnings, {joins} cuts")


def check_series():
    total = Fraction(0)
    for j in range(4, 101):
        total += Fraction(j**3, 4 ** (j - 4))
        if (j + 1) ** 3 > 2 * j**3 or total >= 128:
            raise AssertionError(("cycle sum", j))
    print("Cycle ratios and partial sums checked through length 100.")


if __name__ == "__main__":
    for palette in (1, 2, 3):
        check(palette)
    check_series()
