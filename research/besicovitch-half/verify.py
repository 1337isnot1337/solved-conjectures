"""Integer checks for the five-ball obstruction in the research note."""

from fractions import Fraction
from itertools import combinations


def reflect(box):
    (a, b), (c, d) = box
    return ((1000 - b, 1000 - a), (-d, -c))


def sq_range(i, j):
    lo, hi = i[0] - j[1], i[1] - j[0]
    return max(0, lo, -hi) ** 2, max(abs(lo), abs(hi)) ** 2


def check_coordinates():
    # Coarse intervals containing the isolation box in Lin's six-point paper.
    c, C = Fraction("1.38661"), Fraction("1.38662")
    p, P = Fraction("2.87374"), Fraction("2.87375")
    d, D = 4*c*c - 2*C - P, 4*C*C - 2*c - p
    b = (2*p - 3*C*C + 2*c - 1) / (C + 1)
    B = (2*P - 3*c*c + 2*C - 1) / (c + 1)
    x, X = (5 - P*P)/4, (5 - p*p)/4
    z, Z = (1 + 4*b*b - D*D)/4, (1 + 4*B*B - d*d)/4
    assert 0 < b < B and 0 < d < D
    assert -817 < 1000*x < 1000*X < -812
    assert 578**2 < 10**6*(1-x*x) < 10**6*(1-X*X) < 582**2
    assert -257 < 1000*z < 1000*Z < -253
    assert 687**2 < 10**6*(b*b-z*z) < 10**6*(B*B-Z*Z) < 691**2


def check_packing():
    # All entries are in thousandths. Each box can vary independently.
    o = ((0, 0), (0, 0))
    u = ((-817, -812), (578, 582))
    v = ((-257, -253), (-691, -687))
    boxes = [o, u, v, reflect(u), reflect(v)]
    radii = [170, 820, 560, 290, 1090]
    assert sum(radii) == 2930
    assert 2 * max(radii) < 4000
    margins = []
    for i, j in combinations(range(5), 2):
        ranges = [sq_range(a, b) for a, b in zip(boxes[i], boxes[j])]
        lo, hi = map(sum, zip(*ranges))
        s = radii[i] + radii[j]
        margins.append((lo - s*s, (4000 - s)**2 - hi))
    assert len(margins) == 10
    low, high = map(min, zip(*margins))
    assert low > 0 and high > 0
    print("Ten pairs. Minimum squared margins in millionths:", low, high)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    check_coordinates()
    check_packing()
