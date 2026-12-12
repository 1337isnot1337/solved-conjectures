"""Recount the eight-vertex inequality, five lifts and a cycle overlap in INTEGER.md."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

from check_joint import add, isomorphisms, valid
from check_cross import path_overlap, signature


def check(point=None, full=None):
    graphs, counts, aut = {}, {}, {}
    buckets = defaultdict(list)

    def lookup(g):
        key = tuple(signature(g))
        return next((i for i in buckets[key] if isomorphisms(g, graphs[i])), None)

    for line in Path(__file__).with_name("integer.txt").read_text().splitlines():
        i, x, *g = map(int, line.split())
        g = tuple(g)
        assert i not in graphs and x >= 0 and valid(g) and lookup(g) is None
        graphs[i], counts[i], aut[i] = g, x, isomorphisms(g, g)
        buckets[tuple(signature(g))].append(i)
    if full:
        raw = Path(full).read_bytes()
        assert sha256(raw).hexdigest() == "5478ea60dba4742009c41cc2e61341ac79d510481acdb616f23909442e7be1ed"
        v = list(map(int, raw.split()))
        assert len(v) == 512601 and all(v[i] == x for i, x in counts.items())

    used = set()

    def recount(g, select, divisor, copies=1):
        # Each admissible mask occurs at most once at a fixed embedding.
        # The pairs have different masks, so their increasing order is unique.
        index = lookup(g)
        assert index is not None
        groups = [Counter({index: aut[index]}), Counter(), Counter()]
        masks = []
        for m in range(1 << len(g)):
            if not select(m):
                continue
            assert m.bit_count() >= 3
            h = add(g, m)
            if valid(h):
                masks.append(m)
                i = lookup(h)
                assert i is not None
                groups[1][i] += aut[i]
        for x, y in combinations(masks, 2):
            for e in (0, 1):
                u = add(add(g, x), y | (e << len(g)))
                if valid(u):
                    i = lookup(u)
                    assert i is not None
                    groups[2][i] += aut[i]
        for group in groups:
            for i, a in group.items():
                assert copies*a % divisor == 0
                group[i] = copies*a//divisor
                used.add(i)
        return groups

    def value(groups, k):
        n, m, p = (sum(counts[i]*a for i, a in group.items()) for group in groups)
        d = p - k*m + k*(k+1)//2*n
        return n, m, p, d

    def row(groups, k):
        return {i: a*c for group, c in zip(groups, (k*(k+1)//2, -k, 1))
                for i, a in group.items()}

    # A = 036, B = 147, tail 7-2-5 in this labelling.
    s = graphs[1127]
    assert s == (72, 144, 160, 65, 130, 4, 9, 22) and aut[1127] == 12

    def contact(m):
        return m & 32 and (m & 255).bit_count() >= 3

    small = recount(s, contact, aut[1127])
    assert value(small, 3) == (794852, 2761084, 3498464, -15676)
    print(1127, *value(small, 3))
    if point:
        raw = Path(point).read_bytes()
        assert sha256(raw).hexdigest() == "0b78eb2cfc0966f66d72b083f71315e4a079e4b25f59f276c58dd93d189b49df"
        data = json.loads(raw)["induced_counts"]
        assert len(data) == 48965 and all(data[i] == counts[i] for i in row(small, 3))

    classes = defaultdict(list)
    for m in range(256):
        g = add(s, m)
        if not valid(g):
            continue
        a = (m & 73).bit_count()
        c = (m & 18).bit_count()
        z = m >> 2 & 1
        assert max(a, c) <= 1
        if z-z*a-z*c+a*c:
            i = lookup(g)
            assert i is not None
            classes[i].append(m)
    assert {i: len(ms) for i, ms in classes.items()} == {4462: 6, 4942: 1, 4944: 1, 6031: 6, 6467: 1}
    total = 0
    for i, ms in sorted(classes.items()):
        # Transformations of S permute 0,3,6 arbitrarily and may swap 1,4.
        # Each listed group is exactly one orbit under these permutations.
        key = lambda m: ((m & 73).bit_count(), (m & 18).bit_count(), m & 164)
        assert len(set(map(key, ms))) == 1
        k = 3 - int(bool(contact(ms[0])))
        groups = recount(add(s, ms[0]), contact, aut[1127], len(ms))
        n, m, p, d = value(groups, k)
        print(i, n, m, p, d)
        assert d < 0
        total += d
    assert total == 16*value(small, 3)[-1] == -250816

    assert path_overlap(graphs[6447])
    cycle = recount(graphs[6447], lambda m: m.bit_count() >= 3, aut[6447])
    assert value(cycle, 1) == (2629, 3703, 1060, -14)
    print(6447, *value(cycle, 1))
    assert used == set(graphs)
    rows = Path(__file__).with_name("integer.cuts").read_text().splitlines()
    for ref, line in zip((row(small, 3), row(cycle, 1)), rows, strict=True):
        data = list(map(int, line.split()))
        assert len(data) == 2*len(ref) and dict(zip(data[::2], data[1::2])) == ref
    print("Checked", len(graphs), "types and both expanded inequalities")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check(*sys.argv[1:])
