"""Check arithmetic, four-set counting, and the boundary construction for #1019.

These are partial checks. They do not search for general counterexamples.
Run with Python 3.12 from the directory containing FOUR-SUBFAMILIES.md.
"""

from itertools import combinations, combinations_with_replacement


def check_parameters():
    count = 0
    for t in range(4, 97):
        b = (t - 1) // 3
        for z in range(1, b + 1):
            limit = 5 * t + z + 2
            for m in range(t + 1, t + (z + 2) // 3 + 1):
                cutoff = (limit - m - 1 + 5) // 6
                assert t - b <= cutoff <= t
                assert m <= 2 * cutoff
                assert limit <= 8 * cutoff - 1
                assert t - cutoff >= (2 * t - z) // 6 >= (5 * t) // 18
                for first in range(cutoff, t + 1):
                    cross = (limit + m - 2 * first) // 4
                    assert m <= cross < 2 * cutoff
                    # The smallest possible p_0 is the weakest upper
                    # bound on a, before using the pair from G twice.
                    initial = (limit - m - 2 * first) // 2
                    assert m <= initial <= 2 * cutoff
                    within = (limit - 2 * first) // 3
                    assert m <= within <= initial
                    for second in range(first, t + 1):
                        mixed = (limit + within - 2 * second) // 4
                        assert mixed == (2 * limit - first - 3 * second) // 6
                        assert m <= mixed <= 2 * cutoff
                        count += 1
    return count


def check_counting():
    # An arbitrary four-edge system on six used points is a
    # multiset of nonzero membership masks up to a relabelling of points.
    count = 0
    for masks in combinations_with_replacement(range(1, 15), 6):
        a, b, c, d = (set(i for i, x in enumerate(masks) if (x >> j) & 1)
                      for j in range(4))
        x = a & b
        repeated = sum(mask.bit_count() - 1 for mask in masks)
        assert repeated == (len(x) + len(c & (a | b)) + len(d & (a | b))
                            + len((c & d) - (a | b)))
        # Largest budget admitting both forbidden subsets.
        k = min(len(x - c), len(x - d))
        if len(x) <= 2 * k:
            for e in (c, d):
                assert len(e & (a | b)) >= len(e & a) + len(e & b) - len(x) + k
            count += 1
    return count


def check_boundary():
    # On the complete core the omitted t-sets containing W are all
    # extensions of W, so the remaining omissions have size t-|W|.
    for b in range(1, 101):
        t = 3 * b + 1
        rank = 5 * t + b + 1
        k = t - b
        core_size = 3 * t + 1
        assert rank + 2 == 8 * k
        assert core_size - b == 4 * k
        assert 2 * (2 * t + 1) - (core_size - b) == 2 * k
        assert core_size - b - 1 > 4 * (k - 1)
        assert (core_size - b) + 4 * (rank - (2 * t + 1)) == 3 * rank - 2

    # Enumerate the actual core traces at t=4. After avoiding one
    # prescribed point, the four complementary triples must partition.
    core = set(range(13))
    for w in (1, 2):
        available = core - set(range(w))
        traces = [available - set(s) for s in combinations(available, 4 - w)]
        assert min(len(x & y) for x, y in combinations(traces, 2)) == 5 + w
        assert all(any(not x.intersection(s) for x in traces)
                   for s in combinations(available, 4 - w))
        assert all(set(s).intersection(x) for s in combinations(available, 5 - w)
                   for x in traces)
        if w == 1:
            assert not set.intersection(*(available - set(range(i, i + 3))
                                          for i in (1, 4, 7, 10)))
        else:
            assert all(a & b & c & d for a, b, c, d in combinations(traces, 4))


if __name__ == "__main__":
    parameters = check_parameters()
    masks = check_counting()
    check_boundary()
    print(f"{parameters} budget cases, {masks} cut cases and boundary checks passed.")
