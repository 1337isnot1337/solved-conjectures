"""Exact estimates and independent cell checks for the two-way cutoff.

Run with Python 3 and no third-party packages.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, factorial, gcd, isqrt


def extra(k, ell):
    return max(0, (5**k - 4**k) * 10**ell - (3**k - 2**k) * 12**ell)


def grid_cost(d):
    current = 2**d - 1
    cost = 0
    for side in range(3, d + 1):
        step = side**d - 1
        smaller = gcd(current, step)
        cost += (current // smaller - 1) * step
        current = smaller
        if current == d + 1:
            return cost
    raise AssertionError("grid gcd did not reach the prime")


def bounds(d):
    p = d + 1
    nonunits = F(p**d, 2**d)
    if d & (d - 1):
        # Count slots by the number of middle coordinates, before averaging.
        covered = 2 * d**d
        for h in range(d + 1):
            covered += comb(d, h) * 2**h * (d - 2)**(d - h) * min(h + 1, 3)
        assert covered == 5*d**d - 2*(d-2)**d - 2*d*(d-2)**(d-1)
        return p**d - F(covered, 3) + nonunits, (p+1)**d - p**d

    assert p % 30 == 17
    saved = (d-1)**d - (d-2)**d
    for k in range(1, 10):
        for ell in range(min(20, d-k) + 1):
            count = comb(d, k) * comb(d-k, ell)
            saved += count * (d-16)**(d-k-ell) * extra(k, ell)
    a = p**d - d**d - saved + nonunits
    frame = d*(d-4)**(d-1)
    frame += 7 * sum(comb(d, k) * 6**(k-2) * (d-4)**(d-k)
                     for k in range(2, d+1))
    assert 36*frame == 7*((d+2)**d - (d-4)**d) - 6*d*(d-4)**(d-1)
    b = (d+2)**d - p**d - frame + F((d+4)**d, 2**d)
    return a, b


def finite_cases():
    ceilings = {6: 930, 10: 921, 12: 930, 16: 926, 18: 944,
                22: 950, 28: 955, 30: 956, 256: 970}
    needed = {d for d in range(6, 32)
              if all((d+1) % q for q in range(2, isqrt(d+1)+1))}
    assert set(ceilings) == needed | {256}
    for d, ceiling in ceilings.items():
        a, b = bounds(d)
        x = (1 + grid_cost(d) + (d+1)*a*b/(a+b)) / d**(d+1)
        assert 0 < x < F(ceiling, 1000) < F(39, 40)
        print(f"d={d}: upper bound below {ceiling}/1000")


def constants():
    partial = sum(F(1, factorial(i)) for i in range(15))
    lo, hi = F(27182818, 10**7), F(27182819, 10**7)
    assert lo < partial < partial + F(16, 15*factorial(15)) < hi

    d = 32
    slack = F(1, 100000)
    assert 16 < d * (F(77, 100) - F(2, d))**2
    assert (F(2, d**d) + F(77, 100)**d + d*d*F(17, 32)**d)/d < slack
    assert d * (lo/(2*d) - hi/(2*d*d) - hi/2**d) > F(13, 10)
    assert 2*lo**2 - hi/2 - 5*hi**2/d > 10
    a, b = F(1232063, 10**6), F(4670775, 10**6)
    assert hi - F(5, 3) + 4/(3*lo**2) < a < F(13, 10)
    assert hi**2 - lo < b < 10
    assert slack + a*b/(a+b) < F(39, 40)

    d = 65536
    s = sum(F(extra(k, ell), factorial(k)*factorial(ell))
            for k in range(1, 10) for ell in range(21))
    assert s == F(1436175372711818687914363, 1683905564741400000)
    assert s > 852883
    assert d*(d-28) >= (d-16)**2
    assert 852883*(1-F(128, d-16))/hi**16 > F(957, 10000)
    assert (1-F(1, 2*(d-1)))/hi - 1/lo**2 > F(2325, 10000)
    a, b = F(1391, 1000), F(3242, 1000)
    assert hi - 1 - F(3282, 10000) + hi/2**d < a
    assert (F(29, 36)*hi**2 - lo*(1-F(1, 2*d))
            + (F(7, 36) + F(d, 6*(d-4)))/lo**4 + hi**4/2**d) < b
    assert slack + F(d+1, d)*a*b/(a+b) < F(39, 40)
    print("Rational bounds on all constants passed")


def cells(start, side):
    return product(*(range(t, t+side) for t in start))


def place(board, occupied, start, side):
    assert len(start) == len(board)
    assert all(0 <= t <= b-side for t, b in zip(start, board))
    for cell in cells(start, side):
        assert cell not in occupied
        occupied.add(cell)


def corners(a, k):
    # Suppress core coordinates. The two packings have the same core volume.
    board = (2*a+1,) * k
    total, used = 0, 0
    for r in range(3):
        occupied = set()
        for bits in product((0, 1), repeat=k):
            if sum(bits) % 3 != r:
                place(board, occupied, tuple((a+1)*i for i in bits), a)
        m = (a-1)//2
        slots = [(2*i,) for i in range(m)] + [(a-1, a)]
        slots += [(a+2+2*i,) for i in range(m)]
        for options in product(slots, repeat=k):
            for start in product(*options):
                if all(x not in occupied for x in cells(start, 2)):
                    place(board, occupied, start, 2)
                    break
        if (a, k) == (3, 6):
            # Recover the number of pieces directly in dimension six.
            big = sum(sum(b) % 3 != r for b in product((0, 1), repeat=k))
            small, rem = divmod(len(occupied)-big*a**k, 2**k)
            assert rem == 0
            count = big + small + 7**6 - len(occupied)
            assert count % 7 == 0
            used = count if used == 0 else min(used, count)
        total += len(occupied)
    assert total == (5*(2*a)**k - 2*(2*a-2)**k
                     - 2*k*(2*a-2)**(k-1))
    if used:
        assert used-1 <= bounds(6)[0]


def end_box(k, ell):
    board = (5,)*k + (12,)*ell
    for size in (3, 5):
        occupied = set()
        ends = ([2], range(0, 12, 3)) if size == 3 else ([0], [0, 5])
        for point in product(*([ends[0]]*k + [ends[1]]*ell)):
            place(board, occupied, point, size)
        for point in product(*([range(0, 4, 2)]*k + [range(0, 12, 2)]*ell)):
            overlap = sum(x in occupied for x in cells(point, 2))
            assert overlap in (0, 2**(k+ell))
            if not overlap:
                place(board, occupied, point, 2)
        gain = ((3**k - 2**k) * 12**ell if size == 3
                else (5**k - 4**k) * 10**ell)
        assert len(occupied) == 4**k * 12**ell + gain


def frame():
    for k in (2, 3, 4):
        board = (8, 8) + (6,)*(k-2)
        occupied = set()
        for size, starts in [(3, [(5, 0), (0, 5), (5, 5)]),
                             (2, [(5, 3), (3, 5)])]:
            for pt in starts:
                for tail in product(range(0, 6, size), repeat=k-2):
                    place(board, occupied, pt + tail, size)
        region = {pt for pt in product(*(range(b) for b in board))
                  if max(pt[:2]) >= 5}
        assert occupied <= region
        assert len(region-occupied) == 4 * 6**(k-2)
        assert sum(max(pt[:2]) < 6 for pt in region) == 11 * 6**(k-2)


if __name__ == "__main__":
    constants()
    finite_cases()
    for a, k in [(3, 1), (3, 2), (3, 3), (3, 6), (5, 3), (7, 3)]:
        corners(a, k)
    for k in range(1, 4):
        for ell in range(3):
            end_box(k, ell)
    frame()
    print("Six corner tests, nine end boxes in both grids and three frames passed")
