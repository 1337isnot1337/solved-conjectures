"""Exact finite diagnostics for the two kinds of correlation in the packing step."""

from fractions import Fraction as F
from itertools import product
from math import prod


def proposal_products(Q):
    # Three boards, two rows and two colors each, all edge matchings identity.
    cells = list(product(range(3), range(2), range(2)))
    flags = [1 << z for z in range(12)]
    numer = [1 if row == color else 2 for _, row, color in cells]
    rows, cols, conflict = [], [], []
    for board, row, color in cells:
        rows.append(sum(b for b, (v, r, c) in zip(flags, cells) if (v, r) == (board, row)))
        cols.append(sum(b for b, (v, r, c) in zip(flags, cells) if (v, c) == (board, color)))
        conflict.append(sum(b for b, (v, r, c) in zip(flags, cells)
                            if v != board and r == row and c == color))
    ways = [1]
    for n in numer:
        ways = [w * (Q - n) for w in ways] + [w * n for w in ways]

    def none(mask):
        return F(sum(w for mask0, w in enumerate(ways) if not mask0 & mask), Q**12)

    for i in range(4):
        j, common = i + 4, i + 8
        base = conflict[i] | conflict[j]
        product_den = none(conflict[i]) * none(conflict[j])
        # Omitting the common neighbor would predict a ratio of one.
        assert none(base) / product_den == F(Q, Q - numer[common]) > 1
        for other in (rows[i], cols[i]):
            num = none(base | other | rows[j] | cols[j])
            ratio = num / (product_den * (1 - F(3, Q))**3)
            # Keep endpoint terms. They are first order on this tiny cover.
            linear = numer[common] + numer[i] + 2 * numer[j]
            assert abs(ratio - 1 - F(linear, Q)) <= F(100, Q**2)
            yield ratio, linear


def adjustment_product(tau):
    # (rate, multiplier at i, multiplier at j). None denotes no touch.
    # The last two operations are single-site drops.
    ops = [(1, 3, 0), (2, 0, 2), (1, 2, 2), (1, None, 4),
           (1, 0, None), (2, None, 0)]
    drops = [1, 2]
    prob = [a * tau for a, _, _ in ops]
    no_flag = []
    for u in (1, 2):
        touched = [z for z, op in enumerate(ops) if op[u] is not None]
        p0 = prod(1 - prob[z] for z in touched)
        single = sum(ops[z][u] * prob[z] * p0 / (1 - prob[z]) for z in touched)
        no_flag.append((1 - tau * drops[u - 1] - single) / p0)
    assert min(no_flag) > 0
    first, second, joint = 0, 0, 0
    for state in product((0, 1), repeat=len(ops)):
        mass = prod(p if on else 1 - p for p, on in zip(prob, state))
        values = []
        for u in (1, 2):
            hits = [op[u] for op, on in zip(ops, state) if on and op[u] is not None]
            values.append(no_flag[u - 1] if not hits else hits[0] if len(hits) == 1 else 0)
        first += mass * values[0]
        second += mass * values[1]
        joint += mass * values[0] * values[1]
    assert (first, second) == (1 - tau, 1 - 2 * tau)
    # Two negatively correlated operations, one positive, two drops.
    linear = -2 - 2 + 1 - 1 - 2
    assert abs(joint - 1 - linear * tau) <= 200 * tau**2
    return joint, linear


def main():
    for Q in (1000, 10000, 100000):
        # p=1, theta=3/Q. The two families of flags are independent.
        adj, a = adjustment_product(F(6, Q))
        for ratio, b in proposal_products(Q):
            assert abs(adj * ratio - 1 - F(6 * a + b, Q)) <= F(10000, Q**2)
        print(f"Q={Q} passed 4096 proposal and 64 adjustment patterns, 8 oriented tests.")


if __name__ == "__main__":
    main()
