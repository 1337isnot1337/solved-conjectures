"""Check two-row completion directly, including dense instances needing a swap."""

from itertools import combinations, permutations, product
from random import Random

from check_repair import vamos


def mod_rank(rows, modulus):
    pivots = {}
    for row in rows:
        a = [x % modulus for x in row]
        for col in range(len(a)):
            value = a[col]
            if not value:
                continue
            if col not in pivots:
                scale = pow(value, -1, modulus)
                pivots[col] = [scale * x % modulus for x in a]
                break
            a = [(x - value * y) % modulus for x, y in zip(a, pivots[col])]
    return len(pivots)


def check(reference, edges, X, Y, basis, dense=False):
    n = len(reference)
    assert all(basis(B) for B in (reference, X, Y))
    slots = [tuple(x for j, x in enumerate(reference) if j not in e) for e in edges]
    assert all(sum(i in e for e in edges) == 2 for i in range(n))
    options = [[[basis(K + (x, y)) for y in Y] for x in X] for K in slots]
    orders = list(permutations(range(n)))

    def fills(p):
        return any(all(options[i][u][v] for i, (u, v) in enumerate(zip(p, q)))
                   for q in orders)

    if not dense:
        assert any(map(fills, orders))
        return 0

    # The dense inputs use the standard coordinate basis and one cycle.
    assert all(all(x) for x in X + Y)
    failures = 0
    for p in orders:
        if fills(p):
            continue
        failures += 1
        for i, j in combinations(range(n), 2):
            swapped = list(p)
            swapped[i], swapped[j] = p[j], p[i]
            if fills(swapped):
                break
        else:
            raise AssertionError((X, Y, p))
    return failures


def check_hall_example():
    """Check the rational three-column example by integer determinants."""
    def det(a, b, c):
        return sum(a[i] * (b[(i+1) % 3] * c[(i+2) % 3]
                           - b[(i+2) % 3] * c[(i+1) % 3]) for i in range(3))

    K = ((1, -1, 0), (1, 2, 0), (1, 1, 1))
    X = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    Y = ((1, 1, 0), (1, 0, 1), (0, 1, 1))
    assert all(det(*B) for B in (K, X, Y))
    assert all(any(det(k, x, z) for z in X) for k in K for x in X + Y)
    assert all(det(K[0], X[0], z) == 0 for z in (K[1], X[1]))
    assert all([j for j, y in enumerate(Y) if det(k, x, y)] == [1, 2]
               for k, x in zip(K, X))
    assert all(det(k, x, y) for k, x, y in zip(K, reversed(X), (Y[0], Y[2], Y[1])))
    print("Hall example: the transposition repairs all three columns")


def main():
    check_hall_example()
    tri = [(0, 1), (1, 2), (2, 0)]
    identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

    def independent(B):
        return mod_rank(B, 3) == 3

    full = [(1, i, j) for i, j in product((1, 2), repeat=2)]
    pairs = list(product(combinations(full, 3), repeat=2))
    repairs = sum(check(identity, tri, X, Y, independent, dense=True) for X, Y in pairs)
    assert (len(pairs)*6, repairs) == (96, 48)
    print(f"Dense ternary triangle: {len(pairs)*6} placements, {repairs} required a swap")

    def basis(B):
        return vamos(frozenset(B)) == 4

    rng = Random(453)
    choices = [B for B in combinations(range(8), 4) if basis(B)]
    square = [(0, 1), (1, 2), (2, 3), (3, 0)]
    doubled = [(0, 1), (0, 1), (2, 3), (2, 3)]
    for _ in range(128):
        B, X, Y = rng.choices(choices, k=3)
        for edges in (square, doubled):
            check(B, edges, X, Y, basis)
    print("Vámos: 128 four-cycles and 128 pairs of double edges passed")


if __name__ == "__main__":
    main()
