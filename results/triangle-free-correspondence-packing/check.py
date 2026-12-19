"""Finite diagnostics for the packing proof. Run with Python 3.12 or later."""

from fractions import Fraction as F
from itertools import product
from math import prod


def check_cover():
    # Four 2 by 2 boards. Flip the two colors across every pair of boards.
    # The board graph is complete but the conflict graph is triangle-free.
    cells = list(product(range(4), range(2), range(2)))
    flags = [1 << z for z in range(len(cells))]
    rows, cols, conflict = [], [], []
    for board, row, color in cells:
        rows.append(sum(b for b, (v, r, c) in zip(flags, cells) if (v, r) == (board, row)))
        cols.append(sum(b for b, (v, r, c) in zip(flags, cells) if (v, c) == (board, color)))
        conflict.append(sum(b for b, (v, r, c) in zip(flags, cells)
                            if v != board and r == row and c != color))
    rivals = [(a | b | c) ^ z for a, b, c, z in zip(rows, cols, conflict, flags)]
    assert all(not conflict[i] & conflict[j] for i in range(16)
               for j in range(16) if flags[j] & conflict[i])
    assert (conflict[0] & conflict[4]).bit_count() == 2

    # Compare direct enumeration with the two oriented joint probabilities
    # used for (2) in the one-round estimates. Keep the overlap terms.
    i, j = 0, 5
    assert conflict[i] & flags[j]
    p = [2 if r == c else 1 for v, r, c in cells]  # numerators over 19
    ways = [1]
    for a in p:
        ways = [w * (19 - a) for w in ways] + [w * a for w in ways]
    counts = [0, 0]
    for proposed, mass in enumerate(ways):
        accepted = sum(b for b, others in zip(flags, rivals)
                       if proposed & b and not proposed & others)
        rejected = proposed ^ accepted
        # Charge every restored resource to a rejected proposal on it.
        for resource in rows[::2] + [cols[t] for t in range(16) if t % 4 < 2]:
            if proposed & resource and not accepted & resource:
                assert rejected & resource
        if proposed & (conflict[i] | conflict[j] | rows[j] | cols[j]):
            continue
        for index, other in enumerate((rows[i], cols[i])):
            if not proposed & other:
                counts[index] += mass

    def no_proposal(mask):
        return prod(F(19 - a, 19) for b, a in zip(flags, p) if mask & b)

    for count, other in zip(counts, (rows[i], cols[i])):
        predicted = no_proposal(conflict[i]) * no_proposal(conflict[j])
        for resource, cell in ((other, i), (rows[j], j), (cols[j], j)):
            predicted *= no_proposal(resource ^ flags[cell])
        assert F(count, 19**16) == predicted
    print("65,536 proposal configurations, both orientations and restored resources passed.")


def check_tails():
    # alpha=1/16, L=2^16, U=L^128. Every size-biased tail is rational
    # at the test points, including the equality cases h=R/L and h=R/U.
    alpha, L, eps = F(1, 16), 2**16, F(1, 2**127)
    U, beta = L**128, F(1, L**256)
    for m in range(131):
        t = L**m  # R/h
        v = min(U, max(L, t))
        tail = F(1, 2 ** (min(128, max(1, m)) - 1))
        # Integrate the continuous part, then put the atom on the correct side.
        prob = alpha / (1 + alpha) * (tail / v - eps / U)
        second = alpha / (1 - alpha) * (v * tail - L)
        if t < U:
            prob += eps / U
            psi = tail
        else:
            second += U * eps
            psi = 0
        assert prob * t <= alpha * psi + eps
        if t > L:
            assert second <= 2 * t * (alpha * psi + 2 * eps)
            keep = 1 - beta * prob
            mean = (1 - beta * psi) / keep
            variance = (1 - beta + beta * second) / keep - mean**2
            assert mean <= 1
            assert 0 <= variance <= 10 * beta * t * (alpha * psi + eps)
    print("131 exact Pareto thresholds, including the upper atom, passed.")


if __name__ == "__main__":
    check_cover()
    check_tails()
