"""Small exact tests for the dyadic query argument in ROUNDS.md.

Enumerate occupied bins in a four-level subdivision and stopping histories
in a Fano-plane example. These checks do not address asymptotics.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product


def check_cover():
    # In the finest bins put at most one query in F per bin. Empties may
    # include arbitrary queries outside F. Labels run from 0 to 15.
    depth = 4
    width = 1 << depth
    tested = 0
    for mask in range(1 << width):
        # For each J with a (J+1)st query, follow its path from the root.
        remaining = mask
        while remaining:
            bit = remaining & -remaining
            remaining -= bit
            J = (mask & (bit - 1)).bit_count()
            if not J:
                continue
            left = 0
            span = width
            total = 0
            found = False
            for r in range(1, depth + 1):
                span //= 2
                if bit < 1 << (left + span):
                    continue
                end = left + span
                hits = (mask & ((1 << end) - (1 << left))).bit_count()
                total += hits
                if 2 * r * r * hits >= J and (mask % (1 << end)).bit_count() <= J:
                    found = True
                left = end
            if total != J or not found:
                raise ArithmeticError((mask, J, total))
            tested += 1
    return tested


VERTICES = range(7)
EDGES = tuple(frozenset((i, (i + 1) % 7, (i + 3) % 7)) for i in VERTICES)


@cache
def next_query(history):
    queried = dict(history)
    weights = [(f, 2 ** len(f.intersection(queried))) for f in EDGES
               if all(queried.get(x, True) for x in f)]
    total = len(EDGES) + sum(w for f, w in weights)
    return max((Fraction(sum(w for f, w in weights if x in f), total), x)
               for x in VERTICES if x not in queried)


def prefix(bits, end):
    history = ()
    q = Fraction(0)
    while len(history) < len(bits):
        w, x = next_query(history)
        if not w or q + w * w > end:
            break
        q += w * w
        history += ((x, bits[x]),)
    return history


def check_tilt():
    # Compare full distributions, using unnormalized counts out of 2**7.
    # The first endpoint includes the first query exactly at the boundary.
    first = next_query(())[0] ** 2
    tested = 0
    for end in (first / 2, first, Fraction(1, 8), Fraction(1, 4),
                Fraction(1, 2), Fraction(1), Fraction(7)):
        for f in EDGES:
            ordinary, forced = Counter(), Counter()
            for bits in product((False, True), repeat=len(VERTICES)):
                history = prefix(bits, end)
                answers = [late for x, late in history if x in f]
                if all(answers):
                    ordinary[history] += 2 ** len(answers)
                modified = tuple(x in f or bits[x] for x in VERTICES)
                forced[prefix(modified, end)] += 1
            if ordinary != forced or sum(ordinary.values()) != 2 ** len(VERTICES):
                raise ArithmeticError((end, f))
            tested += 1
    return tested


if __name__ == "__main__":
    print(f"Dyadic covers checked: {check_cover()}")
    print(f"Stopped distribution comparisons: {check_tilt()}")
