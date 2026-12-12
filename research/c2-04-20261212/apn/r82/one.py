"""Finite checks for extremes.md. Use Python 3.12 with assertions enabled."""
from itertools import combinations, product
from collections import Counter


def planes_test():
    # Alternating 6 by 6 matrices are stored by the 15 strict upper entries.
    edges = list(combinations(range(6), 2))
    rows = [[(j, 1 << edges.index(tuple(sorted((i, j)))))
             for j in range(6) if j != i] for i in range(6)]

    def form(*pairs):
        return sum(1 << edges.index(p) for p in pairs)

    def rank(matrix):
        basis = {}
        for row in rows:
            v = sum(1 << j for j, bit in row if matrix & bit)
            while v:
                i = v.bit_length() - 1
                if i not in basis:
                    basis[i] = v
                    break
                v ^= basis[i]
        return len(basis)

    full = [rank(a) == 6 for a in range(1 << 15)]
    assert sum(full) == 13888
    a=form((2,3),(4,5))
    good={v for v in range(1<<15) if full[v] and full[v^a]}
    print(len(good))
    pos=sorted(x for x in good if x<x^a)
    for x,y in combinations(pos,2):
        if x^y not in good:continue
        for z in pos:
            if x^z in good and y^z in good and x^y^z in good:
                print(x,y,z)
                return
    print('none')
planes_test()
