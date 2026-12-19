"""Check two-row completion directly, including dense instances needing a swap."""

from itertools import combinations, permutations, product
from random import Random

from check_repair import vamos
from verify import mod_rank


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


def main():
    tri = [(0, 1), (1, 2), (2, 0)]
    identity = ((1, 0, 0), (0, 1, 0), (0, 0, 1))

    def independent(B):
        return mod_rank(B, 3) == 3

    full = [(1, i, j) for i, j in product((1, 2), repeat=2)]
    pairs = list(product(combinations(full, 3), repeat=2))
    repairs = sum(check(identity, tri, X, Y, independent, dense=True) for X, Y in pairs)
    assert repairs > 0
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
