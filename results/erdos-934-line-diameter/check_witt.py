"""Check the graph parameters and the exact scalar bounds in WITT.md."""
from fractions import Fraction as F
from itertools import combinations, product

from check import bits, truncated_witt


def graph_checks():
    adj = [set(bits(r)) for r in truncated_witt()]
    vertices = set(range(506))
    layers = []
    for i, near in enumerate(adj):
        second = set().union(*(adj[j] for j in near)) - near - {i}
        levels = [{i}, near, second, vertices - {i} - near - second]
        assert list(map(len, levels)) == [1, 15, 210, 280]
        for level, counts in zip(levels, [(0, 15, 0, 0), (1, 0, 14, 0),
                                         (0, 1, 2, 12), (0, 0, 9, 6)]):
            for v in level:
                assert tuple(len(adj[v] & s) for s in levels) == counts
        layers.append(levels)

    wedges = 0
    for i, near in enumerate(adj):
        for j, k in combinations(near, 2):
            assert adj[j] & adj[k] == {i}
            witnesses = sum(len(adj[k] & layers[j][3] & layers[u][3])
                            for u in adj[j] & layers[k][3])
            assert witnesses == 48
            wedges += 1
    assert wedges == 53130
    print(f"All 506 roots and {wedges} two-edge paths checked, 48 witnesses each.")


def scalar_checks():
    # Elimination of the last distance level in (1).
    assert (506 - F(280, 168)*225)*3 == 393
    assert (15 - F(280, 168)*14)*3 == -25
    assert (210 - F(280, 168)*28)*3 == 490
    assert (552 - 393)**2 < 4*225*35
    assert F(225*5, 4) < 393
    assert F(126**2, 20)-425 < 393
    assert 55 - 14*3 - 3**2 > 0
    for a, b, c in [(1108, -F(1144, 3), 60), (584, -F(784, 3), F(296, 9))]:
        assert a > 0 and b*b < 4*a*c
    # The differences are polynomials of degree at most four in each variable.
    # Interpolation on a rational 5 x 5 grid thus proves the identities.
    grid = [F(k, 3) for k in range(5)]
    for p, v in product(grid, repeat=2):
        w = p*p+v
        lower = 2*w + 13*w*w - (1+p)**2*v
        assert 60*lower - 196*(w+2*p/3)**2 == (
            584*v*v + (60-1144*p/3+1108*p*p)*v
            + p*p*(F(296, 9)-784*p/3+584*p*p))
        assert 14*(4 + F(3, 14)*(p-1)**2 - F(2, 7)*(p+1)**2) == 55-14*p-p*p
        assert 4*w*w-(w+p*p)**2 == (w-p*p)*(3*w+p*p)
    for k in range(1, 4):
        a = k + 14
        assert 196 > k*k*(a-1)
        assert k-1+F(a*(a-k), k) == a-1+F((a-k)**2, k)
    print("Elimination, discriminants, polynomial identities and small multipliers checked.")


if __name__ == "__main__":
    assert __debug__, "assertions required"
    scalar_checks()
    graph_checks()
