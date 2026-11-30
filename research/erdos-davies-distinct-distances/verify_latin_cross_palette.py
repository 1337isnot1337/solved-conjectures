"""Exact rational verification of sharpness of the cross-palette obstruction."""
from fractions import Fraction as F


def d2(a, b):
    return sum((x-y)**2 for x, y in zip(a, b))


def antipodal(points):
    return points + [(-x, -y) for x, y in points]


A = antipodal([(F(1), F(0)), (F(3, 5), F(4, 5))])
# If u = (3+4i)/5 and v = (5+12i)/13, then u/v = (63-16i)/65.
B = antipodal([(F(5, 13), F(12, 13)), (F(63, 65), F(-16, 65))])
P = A + B
assert len(set(P)) == 8
for a in P:
    assert d2(a, (0, 0)) == 1
    assert len({d2(a, b) for b in P if b != a}) == 7
D = {d2(a, b) for a in A for b in B}
assert len(D) == 4
assert all({d2(a, b) for b in B} == D for a in A)
assert all({d2(a, b) for a in A} == D for b in B)
print("Sharp 4-by-4 palette:", ", ".join(map(str, sorted(D))))
