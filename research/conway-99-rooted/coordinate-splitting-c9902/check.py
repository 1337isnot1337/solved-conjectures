"""Check the finite residue and lift tables with integer arithmetic only."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

EDGES = [(i, j) for i, j in combinations(range(14), 2) if i // 2 != j // 2]
STARS = [[e for e, pair in enumerate(EDGES) if i in pair] for i in range(14)]
# key = constant s followed by the seven (b_i, t_i) in lexicographic order.
# Letters a,...,e encode b_i=0,...,4, and upper case means t_i=1.
# Entries give m, star bound, g, lift numerator c, charge, cost and root.
TABLE = {
    "1abbbbDD": (4, 1680, 5, [20]*2 + [-13]*8 + [31, -24]*2, 1, 11, 1),
    "1aabbbbb": (5, 1200, 5, [20]*4 + [-13]*10, 1, 11, 1),
    "0ABccddE": (6, 2340, 5, [20, -35, -13, -68] + [9]*4 + [-24]*4 + [53, -2], 1, 25, 2),
    "1Addddee": (6, 2040, 0, [55, 0] + [11]*8 + [-22]*4, 0, 14, -1),
}


def representatives():
    for axes in combinations_with_replacement(product(range(5), range(2)), 7):
        if sum(b for b, t in axes) % 5:
            continue
        opposite = tuple(sorted((-b % 5, t) for b, t in axes))
        size = factorial(7) // prod(factorial(n) for n in Counter(axes).values())
        size *= 2 ** sum(t for b, t in axes)
        for s in (0, 1):
            if s == 0 and axes > opposite:
                continue
            name = str(s) + ''.join(('ABCDE' if t else 'abcde')[b] for b, t in axes)
            a = [(5*s + sign*5*t + 3*b) % 15 for b, t in axes for sign in (1, -1)]
            yield name, a, size * (2 if s or opposite != axes else 1)


def star_minimum(row):
    row = sorted((x % 15 for x in row), reverse=True)
    k, rem = divmod(sum(row), 15)
    assert rem == 0
    return sum((x - 15*(i < k))**2 for i, x in enumerate(row))


def check_lift(name, a, m, lower):
    expected_m, bound, g, c, q, cost, root = TABLE[name]
    assert (m, lower) == (expected_m, bound)
    assert all((x + 11*r - 15*g) % 165 == 0 for x, r in zip(c, a))
    assert (q + 2*g) % 11 == 0
    s = sum(c)
    assert -3*s + 15*q == 165*root
    h = [4*x + c[i ^ 1] - s + 15*q for i, x in enumerate(c)]
    assert all(x % 165 == 0 for x in h)
    b = [x // 165 for x in h]
    energy = sum(x * (4*x + c[i ^ 1]) for i, x in enumerate(c)) + 2*s*s
    assert 165**2 * cost == 121*210*m + 7*energy + 225*99*q*q
    residual = cost - root**2 - sum(x*x for x in b)
    degrees = [3*x + q - root - b[i ^ 1] for i, x in enumerate(b)]
    if m == 6:
        assert 2*residual == sum(map(abs, degrees))
        if q == 1:
            for sign in (1, -1):
                assert sorted(sign*x for x in degrees if sign*x > 0) == [1]*4 + [2, 4]
    print(name, 'm', m, 'root', root, 'anchors', b, 'outer cost', residual, 'rows', degrees)


def main():
    count = total = 0
    hits = set()
    for name, a, weight in representatives():
        count += 1
        total += weight
        w = [a[i] + a[j] for i, j in EDGES]
        h = sum(x*x for x in w)
        lower = sum(star_minimum(w[e] for e in star) for star in STARS)
        for m in range(1, 7):
            if lower <= 420*m and (h + 210*m) % 450 == 0:
                assert name not in hits
                hits.add(name)
                check_lift(name, a, m, lower)
    assert hits == TABLE.keys()
    assert count == 3488 and total == 3**8 * 5**6
    print('Checked', count, 'orbits covering', total, 'residues.')


if __name__ == '__main__':
    main()
