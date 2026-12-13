"""Finite arithmetic in JOINT.md. No graph or solver is required."""
from itertools import combinations, product


def score_checks():
    for a, b in product(range(-1, 4), range(-1, 5)):
        if (a, b) == (3, 4):
            continue
        r = (3*a+4*b) % 6
        assert 8*r >= -15*a-13*b+6*a*a+3*b*b+3*a*b
        assert 7*r >= -8*a+2*b+a*a-2*b*b+2*a*b+12*(a+b != 0)
    assert -15*(-11)-13*18+6*23+3*30+3*(-2) == 153
    assert -8*(-11)+2*18+23-2*30+2*(-2)+12*14 == 251
    for bound, factor, first, limit in [(153, 8, 21, 1551),
                                         (251, 7, 39, 1749)]:
        possible = range((3*(-11)+4*18) % 6, 99*5+1, 6)
        assert min(r for r in possible if factor*r >= bound) == first
        assert 88*15+11*first == limit


def positive_support():
    edges = '01 02 03 04 12 34 15 35 26 46 56'
    neighbors = [set() for _ in range(7)]
    for word in edges.split():
        i, j = map(int, word)
        neighbors[i].add(j)
        neighbors[j].add(i)
    possible = {(i, j) for i, j in combinations(range(7), 2)
                if len(neighbors[i] & neighbors[j]) + (j in neighbors[i]) < 2}
    assert possible == {(1, 4), (1, 5), (2, 3), (2, 6), (3, 5), (4, 6), (5, 6)}
    assert all(any(pair not in possible for pair in combinations(s, 2))
               for s in combinations(range(7), 3))


if __name__ == '__main__':
    score_checks()
    positive_support()
    print("Checked both residue inequalities, score thresholds and exterior pairs.")
