"""Finite tests for REPAIR.md. Run with Python 3 without -O."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, prod


def peel(rows, traces, r, cap):
    """Rows keep their indices, even when their subsets coincide."""
    assert r >= 2 and cap >= 1 and all(traces)
    risks = defaultdict(Fraction)
    for trace in traces:
        for x in trace:
            risks[x] += Fraction(2 * cap, r) ** (len(trace) - 1)
    heavy = {x for x, risk in risks.items() if risk > Fraction(1, 4)}
    live = dict(enumerate(rows))
    degree = Counter(x for row in rows for x in row)
    lists = []
    while live:
        for i, row in live.items():
            good = sorted(x for x in row - heavy if degree[x] <= cap)
            if len(good) >= r:
                lists.append(good[:r])
                degree.subtract(row)
                del live[i]
                break
        else:
            break
    assert max(Counter(x for row in lists for x in row).values(), default=0) <= cap
    if live:
        counts = Counter(x for row in live.values() for x in row)
        for row in live.values():
            assert sum(counts[x] <= cap for x in row - heavy) < r
        return None
    return lists


def check_events(lists, traces, r):
    # Each occurrence of a negative trace is a separate constraint.
    events = []
    for trace in traces:
        options = [[i for i, row in enumerate(lists) if x in row] for x in sorted(trace)]
        for assignment in product(*options):
            if len(set(assignment)) == len(trace):
                events.append(dict(zip(assignment, sorted(trace))))
    weights = [Fraction(2, r) ** len(ev) for ev in events]
    for i in range(len(lists)):
        assert sum(w for ev, w in zip(events, weights) if i in ev) <= Fraction(1, 2)
    for j, ev in enumerate(events):
        adjacent = [1 - weights[k] for k, other in enumerate(events)
                    if k != j and not ev.keys().isdisjoint(other)]
        assert Fraction(1, r) ** len(ev) <= weights[j] * prod(adjacent)
    bad = 0
    for choices in product(*lists):
        violation = any(trace <= set(choices) for trace in traces)
        direct = any(all(choices[i] == x for i, x in ev.items()) for ev in events)
        assert violation == direct
        bad += int(violation)
    assert bad < r ** len(lists)
    return len(events), bad


def check_padding():
    count = 0
    for size in range(1, 9):
        for positive in range(size + 1):
            for dummy in (3 * size, 4 * size):
                late = dummy // 3 + size
                for z in (Fraction(1, size), Fraction(2, size)):
                    total = sum(comb(size - positive, size - j) * (3 * z) ** j
                                * Fraction(comb(late, j), comb(dummy, j))
                                for j in range(positive, size + 1))
                    assert total >= z**positive
                    count += 1
    return count


def check_passes():
    stats = Counter()
    for v, possible, masks in (
        (5, list(map(frozenset, combinations(range(5), 3))), range(1, 1024)),
        (7, [frozenset((x, (x + 1) % 7, (x + 3) % 7)) for x in range(7)], [127]),
    ):
        for mask in masks:
            edges = [e for i, e in enumerate(possible) if mask & (1 << i)]
            patterns = set()
            # For five vertices, enumerating labelled families supplies all
            # orders up to relabelling. For the Fano plane use every order.
            orders = permutations(range(v)) if v == 7 else [range(v)]
            for order in orders:
                positive = frozenset()
                for j, x in enumerate(order, 1):
                    if not any(e <= positive | {x} for e in edges):
                        positive = positive | {x}
                    patterns.add((frozenset(order[:j]), positive))
            for early, positive in patterns:
                defects = [e for e in edges if e.isdisjoint(positive)]
                if not defects or any(e.isdisjoint(early) for e in defects):
                    continue
                rejected = early - positive
                for flips in set(map(frozenset, product(*(e & rejected for e in defects)))):
                    rows = [e & positive for e in edges if e <= positive | flips]
                    traces = [e & positive for e in edges if e.isdisjoint(flips)]
                    assert all(traces) and flips <= rejected
                    possible_repair = False
                    for j in range(len(positive) + 1):
                        for subset in combinations(positive, j):
                            remove = set(subset)
                            after = (positive - remove) | flips
                            proper = all(e - after and e & after for e in edges)
                            criterion = (all(row & remove for row in rows) and
                                         not any(t <= remove for t in traces))
                            assert proper == criterion
                            possible_repair |= proper
                            stats["signings"] += 1
                    lists = peel(rows, traces, 2, 1)
                    stats["trials"] += 1
                    if lists is not None:
                        assert possible_repair
                        check_events(lists, traces, 2)
                        stats["certified"] += 1
                    elif possible_repair:
                        stats["inconclusive"] += 1
                    else:
                        stats["impossible"] += 1
                    if v == 7:
                        assert not possible_repair and lists is None
                        stats["Fano"] += 1
    return stats


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled")
    print("Padding inequalities:", check_padding())
    stats = check_passes()
    assert all(stats[key] for key in ("Fano", "certified", "inconclusive", "impossible"))
    print("Post-pass tests:", dict(sorted(stats.items())))
    # Three lists of length 8. Vertex 0 may be selected by either of two
    # variables. The two injections need not be mutually exclusive.
    rows = [set(range(8)), {0, *range(8, 15)}, set(range(15, 23)), set(range(23, 31))]
    traces = [{0, 15, 23}]
    lists = peel(rows, traces, 8, 2)
    assert lists is not None
    certificate = check_events(lists, traces, 8)
    assert certificate == (2, 15)
    print("Overlapping injections: 2 events, 15 of 4096 outcomes violate the trace")
