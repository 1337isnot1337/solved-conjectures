"""Finite arithmetic checks for the ternary point-triangle argument. No graph search."""
from itertools import combinations, product
from math import comb


def words():
    possible = []
    for m in range(3, 43, 3):
        for b in range(232):
            if not (11*m < 3*b <= 18*m and 9*b >= m*(99-2*m)
                    and b <= 2*m + 5*(84-2*m)):
                continue
            # Moments from ||Ax||^2 and the zero-class indicator.
            z = 99-2*m
            num = 12*(2*m) - (14*(2*m)-6*b) - 196*(2*m) + 168*b
            if num % 9:
                continue
            s1 = num//9
            total = 12*z + 2*z*z - (14*z-2*b)
            if (total - 196*z + 56*b - s1) % 4:
                continue
            s0 = (total - 196*z + 56*b - s1)//4

            def minimum(count, mass):
                q, r = divmod(mass, count)
                return (count-r)*q*q + r*(q+1)**2

            if s1 < minimum(2*m, 2*b):
                continue
            if s0 < minimum(14, 2*m) + minimum(z-15, b-2*m):
                continue
            possible.append((m, b, s0, s1))
    assert {p[0] for p in possible} == {24, 27, 30, 33}
    assert [p for p in possible if p[0] == 24] == [(24, 144, 432, 1728)]
    print("single-word moment profiles", len(possible))


def plane():
    # Enumerate all distributions of seven incident triangles over four
    # nonconstant directions and the monochromatic case.
    allowed = [set(), set(), set()]
    for h in product(range(8), repeat=4):
        if sum(h) > 7:
            continue
        r = [sum(h)-x for x in h]
        if r[0] in (2, 3) and r[1:] == [6]*3:
            allowed[0].add(h)
        for i in (1, 2):
            if all(x in (i+1, i+2) for x in r):
                allowed[i].add(tuple(sorted(h)))
    assert allowed == [{(4, 1, 1, 1)}, {(0, 1, 1, 1), (1, 1, 1, 1)},
                       {(1, 1, 1, 1), (1, 1, 1, 2)}]
    for s in (24, 27, 30, 33):
        k = (72+s)//3 - s
        assert (6*k <= 2*comb(k, 2)) == (s == 24)
    assert 8*comb(4, 2) + (16-14) == 50 < 2*comb(8, 2)
    print("four directions give 50 of 56 required incidences")


def projective_points():
    return [v for v in product(range(3), repeat=4)
            if next((x for x in v if x), None) == 1]


def parity():
    # Identify the span with a coordinate space and include a basis first.
    # This does not require a graph automorphism.
    points = projective_points()
    assert len(points) == 40
    masks = [sum(1 << i for i, v in enumerate(points)
                 if sum(a*b for a, b in zip(u, v)) % 3) for u in points]
    assert all(m.bit_count() == 27 for m in masks)
    assert all((x & y).bit_count() == 18 for x, y in combinations(masks, 2))
    assert all(2*n*n - 180*n + 3960 + 2*n > 30 for n in range(41))
    checks = 0
    for s in (0, 2, 4, 6):
        for rank in range(min(s, 4)+1):
            basis = [points.index(tuple(int(i == j) for i in range(4)))
                     for j in range(rank)]
            extra = [i for i, v in enumerate(points)
                     if not any(v[rank:]) and i not in basis]
            for others in combinations(extra, s-rank):
                odd = 0
                for i in (*basis, *others):
                    odd ^= masks[i]
                e = 40-odd.bit_count()
                # Use the elementary cap bound on each possible even set.
                cap = 10
                if s == 2:
                    cap = 8
                if rank < 4:
                    assert (e-1) % 3 == 0
                    lines = (e-1)//3
                    cap = min(cap, 2*lines if lines else 1)
                    if lines == 5:
                        cap = min(cap, 8)
                assert e > 4*min(e, cap)-12-3*s
                checks += 1
    print("odd-label support configurations checked", checks)


if __name__ == "__main__":
    words()
    plane()
    parity()
