"""Exact finite cross-checks for the exceptional supports and gap counts."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def progressions(n, k):
    return {frozenset((a+i*d) % n for i in range(k))
            for a in range(n) for d in range(1, n)}


def exceptions(n):
    aps = progressions(n, 4)
    counts = Counter()
    for support in combinations(range(n), 4):
        equations = [0, 0]
        witnesses = [False, False]
        for x, y, z, t in permutations(support):
            equations[0] += (2*(x-y)-z+t) % n == 0
            equations[1] += (3*x-y-z-t) % n == 0
            cycle = (x+z, x+t, y+z, y+t)
            loops = (x+x, x+y, y+y, z+t)
            for i, terms in enumerate((cycle, loops)):
                if not witnesses[i]:
                    witnesses[i] = frozenset(a % n for a in terms) in aps
        assert list(map(bool, equations)) == witnesses
        assert equations[0] % 2 == 0 and equations[1] % 6 == 0
        counts.update(tuple(i for i in range(2) if witnesses[i]))
    six = progressions(n, 6)
    for x, y, z in combinations(range(n), 3):
        sums = (x+x, x+y, x+z, y+y, y+z, z+z)
        assert frozenset(a % n for a in sums) not in six
    return counts[0], counts[1]


def paired_orderings(k):
    # Orthogonal equations agree on exactly the two slots in each pair.
    # The second differences form a basis of affine annihilators.
    columns = [tuple(int(i == j) - 2*int(i == j+1) + int(i == j+2)
                     for j in range(k-2)) for i in range(k)]
    assert len(set(columns)) == k
    affine = [p for p in permutations(range(k))
              if all(x-2*y+z == 0 for x, y, z in zip(p, p[1:], p[2:]))]
    assert len(affine) == 2
    for h in range(k+1):
        for l in range(k-h+1):
            s = 2*h+l
            if 0 < s < 2*k:
                assert (h+l+min(2, h))*2*k > (k+2)*s


def check_gaps(n):
    directions = range(1, (n+1)//2)
    all_points = set(range(n))
    patterns = [progressions(n, k) for k in range(1, n+1)]
    total = 0
    for m in range(n+1):
        gap_counts = [0]*n
        for holes in combinations(range(n), m):
            present = all_points.difference(holes)
            longest = max((k for k, runs in enumerate(patterns, 1)
                           if any(run <= present for run in runs)), default=0)
            total += 1
            if not holes:
                assert longest == n
                continue
            gaps = []
            for x, d in product(holes, directions):
                length = next(i-1 for i in range(1, n+1)
                              if (x+i*d) % n in holes)
                gaps.append(length)
                gap_counts[length] += 1
            assert longest == max(gaps)
            # Independent computation from integer lifts after dilation.
            norms = []
            for u in range(1, n):
                residues = sorted(u*(x-holes[0]) % n for x in holes)
                # For a fixed cut the only needed lifts are adjacent periods.
                for i in range(1, m+1):
                    lifts = residues[:i] + [v-n for v in residues[i:]]
                    norms.append(max(lifts)-min(lifts))
            assert n-longest-1 == min(norms)
        if m:
            for k in range(n):
                assert sum(gap_counts[k:]) == (
                    n*len(directions)*comb(n-k-1, m-1))
    return total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    for n in (13, 17, 19):
        print(n, "cycle and loop supports", *exceptions(n))
    for k in range(4, 9):
        paired_orderings(k)
    print("Verified pair signatures and proper projection ranks for k=4,...,8.")
    print("Verified gap and span identities on",
          sum(map(check_gaps, (5, 7, 11, 13))), "subsets.")
