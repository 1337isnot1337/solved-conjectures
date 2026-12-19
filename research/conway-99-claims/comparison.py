"""Finite arithmetic in COMPARISON.md and GLUE.md, plus optional controls."""

from fractions import Fraction as Q
from itertools import product
from math import prod
import sys


def bounds():
    start = []
    for h in range(3):
        a, b, c = 52, -56, 124 - 18*h
        gamma = (1 - Q(25*c + 40*b + 16*a, a*c-b*b)) / 9
        assert gamma == (Q(5, 92), Q(7, 132), Q(1, 20))[h]
        start.append(min(n for n in range(1, 41) if 2*n-gamma*n*n <= min(4, n)))
    assert start == [35, 36, 38]
    print("first possible unmatched counts", start)

    # Primary pairing on two generators of order three and one of order five.
    vectors = list(product(range(3), range(3), range(5)))

    def pairing(x, y):
        return (Q(2*(x[0]*y[0]+x[1]*y[1]), 3) + Q(4*x[2]*y[2], 5)) % 1

    three = [x for x in vectors if x[2] == 0 and pairing(x, x) == Q(2, 3)]
    five = [x for x in vectors if x[:2] == (0, 0) and pairing(x, x) == Q(4, 5)]
    images = {(x, y, z) for x, y, z in product(three, three, five)
              if not pairing(x, y)}
    assert len(images) == 16
    # Pairing projected to the 5-part for a single corner contact.
    assert (2 * Q(4, 5) * pow(4, -1, 5)**2 + Q(2, 5)) % 1 == 0
    print("pairing isometries", len(images))

    # The only cost at most one entries are -1,0,1,2.
    for u, v in product(range(-1, 3), repeat=2):
        if u*(u-1) + v*(v-1) <= 2:
            assert abs(u-v) < 3


def smith_product(matrix):
    """Two Hermite reductions give the product without computing each factor."""
    from flint import fmpz_mat
    rows = fmpz_mat(matrix.tolist()).hnf().tolist()
    basis = [row for row in rows if any(row)]
    cols = fmpz_mat(basis).transpose().hnf()
    factors = [int(cols[i, i]) for i in range(len(basis))]
    assert min(factors) > 0
    return len(basis), prod(factors)


def examples_243(archive):
    from controls import examples, identity, np
    for name, a in examples(archive):
        if len(a) != 243:
            continue
        assert (a.sum(0) == 22).all() and not a.diagonal().any()
        assert (a @ a + a == 20 * identity(243) + 2).all()
        k = 4*identity(243)-a
        rank, det = smith_product(k)
        assert rank == 111
        j = next(j for j in range(1, len(a)) if not a[0, j])
        x, y = np.flatnonzero(a[0] * a[j])
        s = [0, x, j, y]
        f = np.flatnonzero(a[s].sum(0) == 0)
        exterior_rank, exterior_det = smith_product(k[np.ix_(f, f)])
        assert len(f) == 163 and exterior_rank <= rank - 4
        if exterior_rank == rank - 4:
            # 192 = det(4I-C4). Index 1 here is observed for these controls.
            assert exterior_det == 192*det
            print(name, exterior_rank, "index 1", flush=True)
        else:
            print(name, exterior_rank, "rank loss", flush=True)


if __name__ == "__main__":
    bounds()
    if len(sys.argv) > 1:
        examples_243(sys.argv[1])
