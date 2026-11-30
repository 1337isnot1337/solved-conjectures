"""Exact checks of the rectangle identity and the path budget."""
from fractions import Fraction as F
from random import Random


def sub(p, q):
    return tuple(x-y for x,y in zip(p,q))


def dot(p, q):
    return sum(x*y for x,y in zip(p,q))


def sq(p, q):
    z = sub(p,q)
    return dot(z,z)


def main():
    rng = Random(657)
    for _ in range(2500):
        p, P, q, Q = [tuple(F(rng.randrange(-30, 31), 31) for _ in range(2))
                      for _ in range(4)]
        assert sq(p,q)+sq(P,Q)-sq(p,Q)-sq(P,q) == -2*dot(sub(P,p),sub(Q,q))
    # Parallel, centered tangent segments: a genuine alternating rectangle.
    for i in range(1, 30):
        a, b = F(i, 103), F(31-i, 107)
        p, P, q, Q = (-a, 0), (a, 0), (-b, 1), (b, 1)
        assert sq(p,q) == sq(P,Q) and sq(p,Q) == sq(P,q)
        assert abs(sq(p,q)-sq(p,Q)) == 4*a*b
    for _ in range(500):
        sizes = [rng.randrange(1, 41) for _ in range(rng.randrange(1, 31))]
        vertices, edges = sum(sizes), sum(s-1 for s in sizes)
        assert 2*vertices-2*edges == 2*len(sizes)
        assert len(sizes)*max(sizes) >= vertices
    print("Passed 2,500 exact rectangle, 29 alternating examples and 500 budget checks.")


if __name__ == "__main__":
    main()
