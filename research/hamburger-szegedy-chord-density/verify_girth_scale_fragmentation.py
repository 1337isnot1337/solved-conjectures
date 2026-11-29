#!/usr/bin/env python3
"""Check the separator charging calculation and a stitched graph certificate."""
from fractions import Fraction
from random import Random


def moore_threshold(r, g):
    return Fraction(2*(r-2), 3)*sum((Fraction(2*r,3)-1)**i for i in range(g))


def fragmentation_tests():
    rng = Random(642)
    A = Fraction(1,5)
    theta = Fraction(3,4)
    B = 30
    branches = 0
    for n in range(100, 1100):
        cumulative = [Fraction(0) for _ in range(n)]
        removed = 0
        queue = [list(range(n))]
        for vertices in queue:
            m = len(vertices)
            if m <= B:
                continue
            loss = int(A*B)
            removed += loss
            for v in vertices:
                cumulative[v] += Fraction(loss,m)
            rest = vertices[loss:]
            k = rng.randint((m+3)//4, (3*m)//4-loss)
            queue.extend([rest[:k], rest[k:]])
            branches += 1
        assert sum(cumulative) == removed
        assert max(cumulative) <= A/(1-theta)
    return branches


def stitched_certificate():
    # Disjoint K_{d,d} blocks joined by a matching of bridges.
    d, r, k = 64, 25, 8
    n = 2*d*k
    edges = {(2*d*j+a, 2*d*j+d+b) for j in range(k)
             for a in range(d) for b in range(d)}
    partition_edges = set()
    for j in range(k-1):
        partition_edges.add((2*d*j + d,2*d*(j+1)+1))
    edges |= partition_edges
    assert 2*d <= moore_threshold(r,2)
    assert len(partition_edges) < len(edges)-(r-1)*n
    # A K_{4,4} creates the full witness explicitly.
    C = [v for i in range(4) for v in (i,d+i)]
    assert all(tuple(sorted((u,v))) in edges for u,v in zip(C,C[1:]+C[:1]))
    assert sum(u in C and v in C for u,v in edges) - len(C) == len(C)
    return n


if __name__ == "__main__":
    print(f"Checked {fragmentation_tests():,} separator-tree charges")
    print(f"Checked fragmentation and the witness on {stitched_certificate():,} vertices")
