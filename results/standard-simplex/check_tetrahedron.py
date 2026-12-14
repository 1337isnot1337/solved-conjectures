"""Exact checks for the tetrahedral gap, independent of floating point."""
from fractions import Fraction as Q
from itertools import combinations, permutations


def scalar_estimates():
    # Use 3.14 < pi < 22/7 and the alternating Taylor bound on [0,1].
    a = Q(76, 125)
    t = (a - Q(1, 2)) * Q(22, 7)
    assert 0 < t < 1 and t - t**3 / 6 + t**5 / 120 < Q(1, 3)
    c = Q(93, 1000)
    assert (1 - c) ** 2 * 2 * a > 1
    r = Q(47, 100)
    upper = (1 - a) ** 2 / (4 * a)
    lower = r**2 / (4 * Q(314, 100) * a**2 * (1 - r**2))
    for bound in upper, lower:
        assert bound < c * r * (1 + r)
    print("Cutoff margins:", c * r * (1 + r) - upper, c * r * (1 + r) - lower)


def projection_checks():
    # For each untagged block, test all basis arrays of its directed edges.
    for n in range(2, 5):
        labels = range(n)
        for p, q in combinations(labels, 2):
            def h(i, j):
                return int((i, j) == (p, q)) - int((i, j) == (q, p))

            rows = [sum(h(i, j) for j in labels) for i in labels]
            for i, j in permutations(labels, 2):
                value = 2 * h(i, j)
                value += sum(h(i, k) - h(j, k) for k in labels if k not in (i, j))
                assert value == rows[i] - rows[j]
                assert sum(Q(rows[i] - rows[k], n) for k in labels) == rows[i]

    # Fold 2K0-K2-K3 as polynomials in the four exponentials.
    # Each list is (coefficient, monomial), with letters in matrix order.
    def coefficients(terms):
        out = {}
        for value, word in terms:
            out[word] = out.get(word, 0) + value
        return {key: val for key, val in out.items() if val}

    raw = [(2, "ad"), (-1, "a"), (-1, "d")]
    folded = raw + [(-v, w.translate(str.maketrans("abcd", "badc"))) for v, w in raw]
    det = [(1, "ad"), (-1, "bc")]
    shifted = det + [(-1, "a"), (-1, "d"), (1, "b"), (1, "c")]
    assert coefficients(folded) == coefficients(det + shifted)
    print("Edge projections and folded determinant passed.")


if __name__ == "__main__":
    scalar_estimates()
    projection_checks()
