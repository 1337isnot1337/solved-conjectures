"""Deterministic construction for ONE.md. Python 3.8+ and the standard library.

Use construct(rows) with integer masks of outgoing neighbors in vertex order.
The result gives the colors and the list of exceptional vertices.
At most one vertex can miss its quota, by one at an odd degree below 31.
"""

from functools import lru_cache
from itertools import accumulate, permutations
from math import comb


def count(mask):
    return bin(mask).count("1")  # noqa: FURB161 - support Python 3.8 and 3.9


DEGREE_CAP = 43
CUTOFF = 31


def restricted(degrees):
    # All odd degrees are at least 23, except possibly one 21.
    return all(d % 2 == 0 or d >= 21 for d in degrees) and degrees.count(21) <= 1


def local_order(rows, *, promote_21=True):
    """Improve by moving one vertex across an adjacent interval."""
    order = list(range(len(rows)))
    degrees = list(map(count, rows))
    exact = promote_21 and restricted(degrees)
    rank = [23 if exact and d == 21 else min(d, DEGREE_CAP) for d in degrees]
    while True:
        for index, v in enumerate(order):
            for direction in (-1, 1):
                # Positive steps favor leaving the vertex in its present position.
                surplus = 0
                largest = -1
                for j in range(
                    index + direction, -1 if direction < 0 else len(order), direction
                ):
                    hit = (rows[v] >> order[j]) & 1
                    surplus += direction * (1 - 2 * hit)
                    largest = max(largest, rank[order[j]])
                    # A tied move to the left that crosses a higher clipped
                    # degree strictly increases the secondary objective.
                    if surplus < 0 or (
                        direction < 0 and not surplus and largest > rank[v]
                    ):
                        order.insert(j, order.pop(index))
                        break
                else:
                    continue
                break
            else:
                continue
            break
        else:
            return order


@lru_cache(None)
def tails(a, b):
    """Entry h sums the h highest coefficients of (2+z)^a(1+2z)^b."""
    coeff = [comb(b, j) * 2**j for j in range(b + 1)]
    for _ in range(a):
        coeff = [u + 2 * v for u, v in zip([0] + coeff, coeff + [0])]
    return tuple(accumulate(reversed(coeff), initial=0))


def construct(rows, trace=None):
    n = len(rows)
    for v, row in enumerate(rows):
        if not 0 <= row < 2**n or row >> v & 1:
            raise ValueError("Invalid row or loop")
        if any((row >> u & 1) == (rows[u] >> v & 1) for u in range(v)):
            raise ValueError("Expected exactly one arc on each pair")
    order = local_order(rows)
    # Extra vertices appended in the proof never contribute to an original row.
    triples = [order[i : i + 3] for i in range(0, n, 3)]
    colors = [None] * n
    members = [0, 0, 0]
    remaining = [[0] * 4 for _ in rows]
    degrees = list(map(count, rows))
    quota = [d // 2 for d in degrees]
    exact = restricted(degrees)
    # In the restricted case score all violations twice, so a final
    # score below two certifies no violations.
    relax = [int(not exact and d % 2 == 1 and d < CUTOFF) for d in degrees]
    for triple in triples:
        mask = sum(1 << v for v in triple)
        for v, row in enumerate(rows):
            if v not in triple:
                remaining[v][count(row & mask)] += 1

    def score(pending):
        # Common denominator 3**pending. An uncolored vertex still averages
        # over its own color, whose triple is absent from its remaining counts.
        ans = 0
        for v, row in enumerate(rows):
            _, a, b, f = remaining[v]
            undecided = colors[v] is None
            power = pending - a - b - int(undecided)
            assert power >= 0
            numerators = tails(a, b)
            for col in range(3) if undecided else (colors[v],):
                fixed = count(row & members[col])
                # The second tail repeats the first except at small odd
                # degrees, where one extra same-color win is allowed.
                length = a + b + f + fixed - quota[v]
                n0 = max(0, min(a + b + 1, length))
                n1 = max(0, min(a + b + 1, length - relax[v]))
                ans += (numerators[n0] + numerators[n1]) * 3**power
        return ans

    value = score(len(triples))
    assert value < 2 * 3 ** len(triples)
    if trace is not None:
        trace.append((value, 3 ** len(triples)))
    for i, triple in enumerate(triples):
        mask = sum(1 << v for v in triple)
        for v, row in enumerate(rows):
            if v not in triple:
                remaining[v][count(row & mask)] -= 1

        def apply(triple, perm):
            for v, col in zip(triple, perm):
                colors[v] = col
                members[col] |= 1 << v

        options = []
        for perm in permutations(range(3)):
            apply(triple, perm)
            options.append((score(len(triples) - i - 1), perm))
            for col in range(3):
                members[col] &= ~mask
        assert sum(t for t, _ in options) == 2 * value
        value, best = min(options)
        apply(triple, best)
        if trace is not None:
            trace.append((value, 3 ** (len(triples) - i - 1)))
    sizes = list(map(count, members))
    assert max(sizes) - min(sizes) <= 1
    bad = [
        v for v, row in enumerate(rows) if count(row & members[colors[v]]) > quota[v]
    ]
    assert len(bad) == value <= 1
    assert not exact or not bad
    assert all(
        relax[v] and count(rows[v] & members[colors[v]]) == quota[v] + 1 for v in bad
    )
    return colors, bad


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "row", nargs="+", type=int, help="outgoing bit mask, in vertex order"
    )
    args = parser.parse_args()
    try:
        coloring, exceptions = construct(args.row)
    except ValueError as error:
        parser.error(str(error))
    print("Colors", *coloring)
    print("Exceptions", exceptions)
