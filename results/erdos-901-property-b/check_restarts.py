"""Check a prefix restart exactly on a seven-vertex hypergraph.

Use three equal rank intervals, with cuts at 1/3 and 2/3. The small query
budgets exercise selection and conditioning, not the large-n estimates.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product


V = range(7)
EDGES = tuple(frozenset((i, (i + 1) % 7, (i + 3) % 7)) for i in V)
LATE = Fraction(2, 3)
EARLY = Fraction(2, 3)
RHO = Fraction(1, 3) / (LATE * EARLY)
STATES = tuple(product(range(3), repeat=len(V)))


@cache
def weight(edge, history):
    if any(not late and x in edge for x, late in history):
        return 0
    return LATE ** -sum(x in edge for x, _ in history)


@cache
def query(family, start, history):
    initial = sum(weight(f, start) for f in family)
    total = initial + sum(weight(f, history) for f in family)
    used = dict(history)
    return max(((sum(weight(f, history) for f in family if x in f) / total, x)
                for x in V if x not in used), default=(0, None))


@cache
def restart(bits, left, right):
    # Assign each step by its post-increment Q before observing the answer.
    history = ()
    q = 0
    block = set()
    while True:
        w, x = query(EDGES, (), history)
        if not w or q + w*w > right:
            break
        q += w*w
        if q > left:
            block.add(x)
        history += ((x, bits[x]),)
    # A level-one block with budget J = 2 needs one query in the block.
    family = tuple(f for f in EDGES if weight(f, history) and f & block
                   and sum(x in f for x, _ in history) <= 2)
    return history, family


@cache
def finish(bits, start, family):
    history = start
    while True:
        w, x = query(family, start, history)
        if w <= Fraction(1, 10):
            return history
        history += ((x, bits[x]),)


def check_atom(history, count):
    # Every unqueried coordinate must still allow every rank interval.
    expected = 3 ** (len(V) - len(history)) * 2 ** sum(late for _, late in history)
    if count != expected:
        raise ArithmeticError((history, count, expected))


def check_restart(left, right):
    starts, stops, peek = Counter(), Counter(), Counter()
    ordinary, tilted, common = Counter(), Counter(), Counter()
    for ranks in STATES:
        bits = tuple(t > 0 for t in ranks)
        h, family = restart(bits, left, right)
        if not family:
            continue
        starts[h] += 1
        w, x = query(EDGES, (), h)
        if w and bits[x]:  # Negative control: peek at the next parent answer.
            peek[h] += 1
        end = finish(bits, h, family)
        stops[h, end] += 1
        seen = set(dict(end))
        for f in family:
            ordinary[h, f, end] += weight(f, end) / weight(f, h)
            forced = tuple(bit or i in f for i, bit in enumerate(bits))
            tilted[h, f, finish(forced, h, family)] += 1
        for e in EDGES:
            if all(ranks[i] < 2 for i in e):
                for f in EDGES:
                    if e & f & seen:
                        common[e, f] += weight(f, end)

    for h, count in starts.items():
        check_atom(h, count)
    for (_, end), count in stops.items():
        check_atom(end, count)
    if not peek or any(3 * count != 2 * starts[h] for h, count in peek.items()):
        raise ArithmeticError("The negative control did not expose a later answer")
    if +ordinary != tilted:  # Drop zero-count keys on paths killed by a query.
        raise ArithmeticError("The restarted likelihood changed the stopped law")
    limit = len(STATES) * EARLY ** 3 * RHO
    for e, f in product(EDGES, repeat=2):
        if common[e, f] > limit:
            raise ArithmeticError((e, f, common[e, f], limit))
    return len(starts), len(stops), len({(h, f) for h, f, _ in tilted})


if __name__ == "__main__":
    for b in (Fraction(1, 8), Fraction(3, 16), Fraction(1, 4), Fraction(5, 16)):
        for a in (0, b/2):
            counts = check_restart(a, a+b/2)
            print(f"({a}, {a+b/2}]: starts, stops, tilted laws = {counts}")
