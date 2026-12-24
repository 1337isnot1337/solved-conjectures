"""Compare the forced test with direct mod-4 enumeration on connected graphs.
Python 3.10+, SymPy, NumPy and NetworkX. Reuse the spectral lattice and baseline
criterion from verify_modular.py. The reference sign search uses integer dot products.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations
import networkx as nx
import sympy as sp
from verify_modular import spectral_blocks, modular_component_criterion

if not __debug__:
    raise RuntimeError("Enable assertions")


def components(B):
    fs = [sp.Poly(f, modulus=2) for f, _, _ in B]
    remaining = set(range(len(B)))
    while remaining:
        todo = [remaining.pop()]
        comp = set(todo)
        while todo:
            i = todo.pop()
            adjacent = {j for j in remaining if fs[i].gcd(fs[j]).degree() > 0}
            remaining -= adjacent
            comp.update(adjacent)
            todo.extend(adjacent)
        yield comp


def mask(v):
    return sum((x % 2) << i for i, x in enumerate(v))


def rank_test(B):
    """Optional Rado reduction. This small comparison enumerates index subsets."""
    for comp in components(B):
        ids = [i for i in comp if all(sum(w) % 2 == 0 for w in B[i][2])]

        def deficit(J):
            pivots = {}
            for i in J:
                for row in B[i][2]:
                    assert insert(pivots, mask(row), 0)
            return len(J) - len(pivots)

        J = max(
            (S for r in range(len(ids) + 1) for S in combinations(ids, r)), key=deficit
        )
        if sum(Fraction(1, 2 ** len(B[i][2])) for i in J) >= 1:
            return False
    return True


def insert(pivots, x, t):
    """Add a binary linear equation. Return False for inconsistency."""
    while x:
        p = x.bit_length()
        if p not in pivots:
            pivots[p] = (x, t)
            return True
        u, v = pivots[p]
        x ^= u
        t ^= v
    return not t


def forced_test(events):
    """Each forbidden event is a conjunction of binary equations. None means undecided."""
    forced = {}
    while True:
        rest = []
        for event in events:
            tmp = forced.copy()
            if not all(insert(tmp, x, t) for x, t in event):
                continue
            added = [tmp[p] for p in tmp if p not in forced]
            if not added:
                return False
            if len(added) == 1:
                x, t = added[0]
                assert insert(forced, x, 1 - t)
                break
            rest.append(added)
        else:
            total = sum(Fraction(1, 2 ** len(r)) for r in rest)
            if total < 1:
                return True
            if total > 1:
                return None
            for r, s in combinations(rest, 2):
                temp = forced.copy()
                if all(insert(temp, x, t) for x, t in r + s):
                    return True
            return False


def events_for(B):
    return [
        [(mask(w), sum(w) // 2 % 2) for w in rows]
        for f, _, rows in B
        if all(sum(w) % 2 == 0 for w in rows)
    ]


def synthetic_check():
    import random

    rng = random.Random(306)
    total = 0
    # Four parallel codimension-two flats cover. Repetition leaves an opening.
    parallel = [[(1, i & 1), (2, i >> 1)] for i in range(4)]
    assert forced_test(parallel) is False
    assert forced_test(parallel[:3] + parallel[:1]) is True
    for n in range(2, 10):
        for _ in range(350):
            events = [
                [
                    (rng.randrange(1, 2**n), rng.randrange(2))
                    for _ in range(rng.randrange(1, 5))
                ]
                for _ in range(rng.randrange(1, 8))
            ]
            if sum(len(event) > 1 for event in events) > 4:
                continue
            brute = any(
                all(
                    any((b & x).bit_count() % 2 != t for x, t in event)
                    for event in events
                )
                for b in range(2**n)
            )
            assert forced_test(events) == brute
            total += 1
    print("Synthetic comparisons", total, "plus 2 equality cases")


def direct(B, n):
    for b in range(2 ** (n - 1)):
        s = [1 - 2 * ((b >> i) & 1) for i in range(n)]
        if all(
            any(sum(x * y for x, y in zip(s, w)) % 4 for w in rows) for _, _, rows in B
        ):
            return b


def main():
    counts = Counter()
    for G in nx.graph_atlas_g():
        if len(G) < 2 or not nx.is_connected(G):
            continue
        G = nx.convert_node_labels_to_integers(G)
        n = len(G)
        B = spectral_blocks(G)
        old = modular_component_criterion(B)
        hybrid = rank_test(B)
        b = direct(B, n)
        result = forced_test(events_for(B))
        assert result == (b is not None)
        counts["forced yes"] += result is True
        counts["forced no"] += result is False
        assert not old or hybrid
        assert not hybrid or b is not None
        counts[n] += 1
        counts["old"] += old
        counts["hybrid"] += hybrid
        counts["direct"] += b is not None
    print(counts)
    assert [counts[i] for i in range(2, 8)] == [1, 2, 6, 21, 112, 853]
    assert counts["hybrid"] == 860
    assert counts["forced yes"] == 951 and counts["forced no"] == 44
    assert counts["old"] == 775 and counts["direct"] == 951


if __name__ == "__main__":
    synthetic_check()
    main()
