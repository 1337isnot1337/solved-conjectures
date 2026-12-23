"""Finite cross-checks for RECTANGLES.md. Run with Python 3.10 or later."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Run without -O so that assertions are enabled.")


def chart_check(A, two):
    """Check variable block charts by maximizing each block separately.

    For fixed S and H, all terms are nonnegative. Each block chooses
    M, s, t independently with M*s = S. The sum of the maxima therefore
    also tests all subsets of the available blocks and all combinations.
    """
    totals = Counter()
    for i in range(1, 5):
        pts = [x for x in A if 2**(i-1) <= x < 2**i]
        if len(pts) < 4:
            continue
        best = Counter()
        for S in (2, 3, 4, 6, 8):
            for M in range(2, S+1):
                if S % M:
                    continue
                s = S//M
                for t in (-3, 0, 1):
                    cells = {((x+t) % M, (x+t)//M) for x in pts}
                    local = Counter()
                    for (x,y), (u,v) in combinations(sorted(cells), 2):
                        if x == u or y >= v or (u,y) not in cells or (x,v) not in cells:
                            continue
                        if y % s != v % s:
                            continue
                        for h,k in product(range(1,5), repeat=2):
                            if x//h == u//h and y//(s*k) == v//(s*k):
                                # Four orientations of ordered opposite corners.
                                local[S,h,k] += 4
                    for key, value in local.items():
                        best[key] = max(best[key], value)
        totals.update(best)
    for (_,h,k), value in totals.items():
        assert value <= (4 if two else 8) * (h-1)*(k-1)
    return totals[2,2,2]


def check_rectangles():
    # Exhaust all sets, using the unordered representation convention.
    upper = 12
    shapes = list(combinations(range(1, 5), 2))
    maxima = {shape: 0 for shape in shapes}
    chart_max, good_sets, two_sets = 0, 0, 0
    for mask in range(1 << upper):
        A = {i+1 for i in range(upper) if mask >> i & 1}
        sums = Counter(i+j for i,j in combinations_with_replacement(A, 2))
        if max(sums.values(), default=0) > 3:
            continue
        good_sets += 1
        two = max(sums.values(), default=0) <= 2
        two_sets += two
        count = chart_check(A, two)
        if A == {8,9,10,11}:
            assert two and count == 4
        for d, e in shapes:
            Z = [z for z in A if {z+d, z+e, z+d+e} <= A]
            assert not two or len(Z) <= 1
            assert all(abs(x-y) in (d,e) for x,y in combinations(Z, 2))
            maxima[d,e] = max(maxima[d,e], len(Z))
            if not Z:
                continue
            # A single global chart. Dropping the dyadic-block filter
            # can only increase its number of admissible starts.
            for M in range(d+1, e+1):
                if e % M == 0:
                    for t in range(M):
                        count = sum((z+t) % M + d < M for z in Z)
                        assert count <= 2
                        chart_max = max(chart_max, count)
    assert maxima == {(d,e): 3 if e == 2*d else 2 for d,e in shapes}
    assert chart_max == 2
    print(f"#158: {1 << upper} subsets, {good_sets} B2[3] sets, {two_sets} B2[2] sets. Maxima {maxima}. "
          f"Max admissible starts in a single chart {chart_max}.")


if __name__ == "__main__":
    check_rectangles()
