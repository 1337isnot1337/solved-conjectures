"""Base case of CHAIN.md. Run with assertions enabled."""

from functools import reduce
from itertools import combinations
from operator import or_

from check_leaf import allowed, degree, minimum_covers
from check_thirty_three import TENS


def check():
    edges = TENS[0]
    assert allowed(edges)
    d = degree(edges)
    assert [d[1 << i] for i in range(3)] == [1, 2, 2]
    assert len(d) == 10 and min(d[x] for x in d if x != 1) == 2
    # A repeated six-point neighbourhood would give Q8.
    supports = [sum(e ^ x for e in edges if e & x) for x in d if d[x] == 3]
    assert len(supports) == len(set(supports))
    for k in range(1, len(edges)+1):
        for family in combinations(edges, k):
            assert reduce(or_, family).bit_count() >= k+2
    size, covers = minimum_covers(edges)
    assert size == 4 and all(any(c & x for c in covers) for x in d)
    assert any(c & 6 == 6 for c in covers)
    assert all(not (c & 1 and c & 6) for c in covers)
    for i in range(len(edges)):
        assert minimum_covers(edges[:i]+edges[i+1:])[0] == 3
    print(len(covers), "minimum transversals, all base checks passed")


if __name__ == "__main__":
    check()
