"""Finite checks of the trace and functional graph arguments in PROOF.md.

Run with Python 3.10 or later. No third-party packages are needed.
These checks do not prove the asymptotic result or its uniqueness claim.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb


def bits(mask):
    """Return the occupied singleton masks."""
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def packing_number(family):
    """Give the maximum number of pairwise disjoint members within a mask."""
    through = {}
    for item in family:
        assert item
        for bit in bits(item):
            through.setdefault(bit, []).append(item)

    @cache
    def pack(mask):
        if mask == 0:
            return 0
        first = mask & -mask
        best = pack(mask ^ first)
        for item in through.get(first, []):
            if item & mask == item:
                best = max(best, 1 + pack(mask ^ item))
        return best

    return pack


def check_traces(k):
    d, m = k - 1, k // 2
    x, core = 1 << (2 * d), (1 << (2 * d + 1)) - 1
    left = [1 << i for i in range(d)]
    right = [u << d for u in left]
    left0 = sum(left[m - 1 :])
    right0 = sum(right[m - 1 :])
    special = right[-1]
    pairs = {u | v for u in left for v in right}
    for u, v in zip(left[: m - 1], right[: m - 1]):
        pairs.remove(u | v)
        pairs.update([u | x, x | v])
    assert len(pairs) == d * d + m - 1

    nbr = {bit: 0 for bit in bits(core)}
    for pair in pairs:
        for bit in bits(pair):
            nbr[bit] |= pair ^ bit
    assert all(nbr[v].bit_count() == d - int(v == x) for v in bits(core))

    def allowed(mask):
        if mask == 0:
            return False
        if all(mask & nbr[v] for v in bits(mask)):
            return True
        if not mask & x or mask & nbr[x]:
            return False
        if not mask & left0 or not mask & right0:
            return False
        return bool(mask & special or (mask & left0) == left0)

    traces = {mask for mask in range(1, core + 1) if allowed(mask)}
    counts = Counter(mask.bit_count() for mask in traces)
    assert all(mask.bit_count() >= 2 for mask in traces)
    assert {mask for mask in traces if mask.bit_count() == 2} == pairs
    triple_count = k**3 - 4 * k**2 + 6 * k - 3
    assert counts[3] == triple_count
    assert 2 * (triple_count - len(pairs) * core.bit_count()) == -2 * k**3 + 9 * k - 6

    more = Counter(
        mask.bit_count() for mask in traces
        if mask & x and not mask & (special | nbr[x])
    )
    assert more == Counter({m + j + 1: comb(m - 1, j) for j in range(1, m)})

    # Reconstruct allowable nonempty traces from pair/triple star tests alone.
    # For a center v in Q, packing d disjoint petals outside Q forbids Q.
    small = pairs | {x | special | u for u in bits(left0)}
    for e, f in combinations(pairs, 2):
        if e & f:
            small.add(e | f)
    assert small == {mask for mask in traces if mask.bit_count() <= 3}
    assert packing_number(small)(core) == d
    pack = {
        v: packing_number({mask ^ v for mask in small if mask & v})
        for v in bits(core)
    }
    for mask in range(1, core + 1):
        possible = all(pack[v](core ^ mask) < d for v in bits(mask))
        assert possible == (mask in traces), (k, mask, possible)

    # The only possible isolated point of a permitted trace is x.
    for mask in traces:
        for v in bits(mask):
            if not nbr[v] & mask:
                assert v == x
    # Traces omitting special need not contain a small trace through x.
    exceptions = [mask ^ x for mask in traces if mask & x and not mask & nbr[x]]
    assert all(a & b for a, b in combinations(exceptions, 2))
    print(f"k={k} tested={core} allowed={len(traces)} "
          f"pairs={counts[2]} triples={counts[3]} extra={sum(more.values())}")


def check_arrows(r):
    vertices = set(range(r))
    options = [sorted(vertices - {i}) for i in range(r)]
    counts = Counter()
    for arrows in product(*options):
        # Seed all indegree-zero positions, then one per remaining bare cycle.
        sources = vertices - set(arrows)
        seen = set()
        for v in sources:
            while v not in seen:
                seen.add(v)
                v = arrows[v]
        seeds = len(sources)
        while seen != vertices:
            seeds += 1
            v = min(vertices - seen)
            while v not in seen:
                seen.add(v)
                v = arrows[v]
        if seeds < r - 2:
            counts["lower"] += 1
        elif len(set(arrows)) == 2:
            u, v = set(arrows)
            assert arrows[u] == v and arrows[v] == u
            counts["pair"] += 1
        else:
            assert r == 4 and all(arrows[arrows[i]] == i for i in range(r))
            counts["double"] += 1
    assert sum(counts.values()) == (r - 1) ** r
    assert counts["pair"] == comb(r, 2) * 2 ** (r - 2)
    assert counts["double"] == (3 if r == 4 else 0)
    print(f"r={r} tested={sum(counts.values())} "
          f"pair={counts['pair']} double={counts['double']}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are checked.")
    for petals in (4, 6, 8):
        check_traces(petals)
    for size in range(4, 8):
        check_arrows(size)
