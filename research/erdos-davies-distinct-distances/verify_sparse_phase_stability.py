"""Check the exact identities and consensus extraction for sparse phase laws."""

from fractions import Fraction
from itertools import combinations


def rows(k, s):
    return {x: tuple(int((x+h) % k in s) + int((x-h) % k in s)
                     for h in range(k)) for x in s}


def verify(k, s, verify_defects=True):
    m = len(s)
    c = rows(k, s)
    p = min(s)
    disagreement = max(sum(a != b for a, b in zip(c[x], c[y]))
                       for x in s for y in s)
    # An admissible delta can use the exact discrepancy count instead of
    # 4*epsilon*m. Choosing a rational upper bound is not needed to test
    # the identities; restrict extraction to exact and very-close inputs.
    if verify_defects:
        for x, y in combinations(s, 2):
            h = (y-x) % k
            defect = [int((x+v) % k in s) - int((x+h-v) % k in s)
                      for v in range(k)]
            assert all(defect[(v+h) % k]-defect[v] == c[y][v]-c[x][v]
                       for v in range(k))
            if c[p][h] == 1:
                errors = sum(c[z][h] != 1 for z in s)
                assert sum(a == 1 for a in defect) <= 2*disagreement + errors
    for h in range(k):
        overlap = sum((x+h) % k in s for x in s)
        assert sum(c[x][h] for x in s) == 2*overlap
    if disagreement == 0 or not verify_defects:
        delta = Fraction(1, 100)
        a = {h for h in range(k) if sum((x+h) % k not in s for x in s)
             <= delta*m}
        hset = {(x+y) % k for x in a for y in a}
        assert all((x+y) % k in hset for x in hset for y in hset)
        rounded = {z for z in range(k) if sum((z+h) % k in s for h in hset)
                   * 2 > len(hset)}
        assert len(rounded) in (len(hset), 2*len(hset))
        assert len(s ^ rounded) <= 1


def main():
    small = 0
    for k in range(2, 11):
        for mask in range(1, 1 << k):
            verify(k, {j for j in range(k) if mask >> j & 1})
            small += 1
    # Two cosets in a sparse ambient group, with one slot missing.
    k = 8*101
    s = {8*j+a for j in range(101) for a in (0, 1)} - {0}
    verify(k, s, verify_defects=False)
    print(f"{small} small sets and one sparse, nonexact two-coset example passed")


if __name__ == "__main__":
    main()
