"""Test endpoint counts and tight- and loose-palette model blocks."""
from fractions import Fraction as F
from random import Random


def sq(a, b):
    return sum((x-y)**2 for x, y in zip(a, b))


def center(A):
    return tuple(F(sum(c), len(A)) for c in zip(*A))


def test(A, B):
    m = len(A)
    assert m == len(B)
    mat = [[sq(p,q) for q in B] for p in A]
    assert all(len(set(row)) == m for row in mat)
    assert all(len(set(col)) == m for col in zip(*mat))
    palette = set().union(*map(set, mat))
    a, b = center(A), center(B)
    r2 = max(sq(p,p2) for p in A for p2 in A)
    s2 = max(sq(q,q2) for q in B for q2 in B)
    al, be = [sq(p,b) for p in A], [sq(q,a) for q in B]
    for direction in (-1, 1):
        aa = [direction*v for v in al]
        bb = [-direction*v for v in be]
        na = sum((v-min(aa))**2 <= 16*r2*s2 for v in aa)
        nb = sum((v-min(bb))**2 <= 16*r2*s2 for v in bb)
        assert len(palette) >= 2*m-min(na,nb)
    if len(palette)*4 <= 5*m:
        assert (max(palette)-min(palette))**2 <= 64*r2*s2
    return len(palette)


# Fully matched separated blocks: each side splits evenly into two points.
assert test([(0,-3),(0,3)], [(100,-5),(100,5)]) == 2
# Nearly longitudinal blocks: the overlap test recovers 2m-1 exactly.
for m in range(2,31):
    A = [(i,0) for i in range(m)]
    B = [(10*m*m+i,0) for i in range(m)]
    assert test(A,B) == 2*m-1

rng = Random(657)
accepted = 0
for i in range(300):
    m = rng.randrange(3,10)
    A = [(k,rng.randrange(-12,13)) for k in range(m)]
    B = [(i+30+k,rng.randrange(-12,13)) for k in range(m)]
    try:
        assert all(len({sq(p,q) for q in B}) == m for p in A)
        assert all(len({sq(p,q) for p in A}) == m for q in B)
    except AssertionError:
        continue
    test(A,B)
    accepted += 1
assert accepted >= 200
print(f"Checked the two-lane block, 29 longitudinal blocks and {accepted} random blocks.")
