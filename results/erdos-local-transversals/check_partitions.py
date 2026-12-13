"""Finite diagnostics for the random partition and matching arguments."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def trial_check():
    # Labels 0 and 2 are distinct even though they have the same support.
    edges = [{0, 1, 2}, {1, 2, 3}, {0, 1, 2}, {2}, {0, 3}, {0, 1}]
    rank, p = 3, Q(1, 5)
    vertices = set.union(*edges)
    deg = {u: sum(u in e for e in edges) for u in vertices}
    q = (1-p)**(max(deg.values())+1)
    retain = {u: q/(1-p)**deg[u] for u in vertices}
    counts = 0
    for v in vertices:
        away = [e for e in edges if v not in e]
        for e in edges:
            if v not in e:
                continue
            mean = Q()
            # Given v survives, average the extra coins exactly, for each
            # realization of all still random activations.
            for mask in product((0, 1), repeat=len(away)):
                if any(on and e & f for on, f in zip(mask, away)):
                    continue
                prob = prod(p if on else 1-p for on in mask)
                mean += prob * prod(retain[u] for u in e-{v}) * q**(rank-len(e))
            excess = sum(deg[u] for u in e-{v}) - sum(bool(f & e) for f in away)
            assert excess == sum(max(0, len(e & f)-1) for f in edges)
            assert mean == q**(rank-1) / (1-p)**excess
            counts += 1
    print("Conditional survival identities", counts)


def partition_check():
    # Nine points of the affine plane of order three, four directions.
    labels = range(12)
    W = [(x, z) for x in range(3) for z in range(3)]
    classes = [sum(1 << i for i, (x, z) in enumerate(W)
                   if (x if a == 3 else (z-a*x) % 3) == b)
               for a in range(4) for b in range(3)]
    assert all(c.bit_count() == 3 for c in classes)
    assert all(sum(classes[3*a:3*a+3]) == 511 for a in range(4))
    total = 0
    worst = []
    for deleted in range(6):
        largest = 0
        for erased in combinations(labels, deleted):
            available = [[0]+[classes[j] for j in range(3*a, 3*a+3)
                              if j not in erased] for a in range(4)]
            missed = min(9-(u | v | w | z).bit_count()
                         for u, v, w, z in product(*available))
            # Independent enumeration of the test points as choices of four labels.
            scenarios = [(z, 3+(z-x) % 3, 6+(z-2*x) % 3, 9+x) for x, z in W]
            choices = [[j for j in range(3*a, 3*a+3) if j not in erased] or [-1]
                       for a in range(4)]
            assert missed == min(sum(set(row).isdisjoint(edge) for row in scenarios)
                                 for edge in product(*choices))
            largest = max(largest, missed)
            total += 1
        worst.append(largest)
    print("Small deletion sets", total, "maximum misses", worst)
    assert worst == [0, 0, 0, 2, 2, 2]
    assert total == sum(comb(12, i) for i in range(6))


def moments():
    cases = 0
    for y in range(2, 14):
        for d in range(1, 9):
            for b in range(y+1):
                # One partition, b deleted classes and y specified points.
                exact = sum(2**j * comb(b*d, j) * comb((y-b)*d, y-j)
                            for j in range(y+1))
                assert Q(exact, comb(y*d, y)) <= (1+Q(b, y))**y
                cases += 1
    print("Sampling without replacement", cases)


if __name__ == "__main__":
    trial_check()
    partition_check()
    moments()
