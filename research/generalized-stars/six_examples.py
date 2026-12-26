"""Evaluate the six-uniform bound and check three separating families."""

from itertools import product
from math import prod

from examples import bound


FAMILIES = [
    (5, (0, 1, 1, 0, 0)),
    (7, (1, 0, 3, 0, 0)),
    (21, (0, 3, 8, 1, 0)),
]


def terms(n, degrees):
    """The homogeneous term and the three rows in six.md, zero if absent."""
    a, b, c, d, _ = degrees
    u = b * c * min(a, d)
    v = min(u, c * d)
    return (
        bound(6, n, degrees),
        n**4 * min(b, c)**2 if min(b, c) > 1 else 0,
        n**3 * a * b * c**3 if c > 1 and a * b > 1 else 0,
        n**3 * u * v * c if min(b, c, d) > 1 else 0,
    )


def six_bound(n, degrees):
    return min(n**6, max(terms(n, degrees)))


def controls():
    """Check the encoding on small lists and after deleting each winning term."""
    from pysat.solvers import Solver
    from six_order import clauses, constructions

    def value(n, d, word):
        def factor(t):
            return prod(v for i, v in enumerate(d, 1) if t & (1 << i))

        return n**(6 - len(word)) * prod(min(map(factor, q)) for q in word)

    count = 0
    for degrees in product((1, 2, 3), repeat=5):
        active = tuple(i for i, v in enumerate(degrees, 1) if v > 1)
        if active:
            words = constructions(active)
            assert max(value(251, degrees, w) for w in words) == six_bound(251, degrees)
            count += 1
    print(count, "formula comparisons")

    for h, powers in FAMILIES:
        n = 2**h
        degrees = tuple(2**a for a in powers)
        active = tuple(i for i, v in enumerate(degrees, 1) if v > 1)
        words = constructions(active)
        winner = six_bound(n, degrees)
        kept = [w for w in words if value(n, degrees, w) < winner]
        assert len(kept) + 1 == len(words)
        cnf, _ = clauses(active, kept)
        for engine in ("cadical195", "glucose42"):
            with Solver(name=engine, bootstrap_with=cnf) as solver:
                assert solver.solve() is True
            print(active, engine, "SAT without winning term or extra products")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    # Every term is a power of the same base. Comparing at base two
    # compares the exponents for every integer base greater than one.
    for row, (h, powers) in enumerate(FAMILIES, 1):
        n = 2**h
        degrees = tuple(2**a for a in powers)
        values = terms(n, degrees)
        assert prod(degrees) < n
        assert all(v == 0 or v.bit_count() == 1 for v in values)
        assert values[row] > max(v for i, v in enumerate(values) if i != row)
        print(h, powers, tuple(v.bit_length() - 1 if v else "-" for v in values))
    if args.controls:
        controls()
