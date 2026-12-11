"""Exact finite checks of the adaptive process and the free-intersection count."""

from collections import Counter
from fractions import Fraction
from itertools import product


def run_family(edges, cut):
    """Weights are in units of 2**(-n). The cut can stop a path early."""
    n = len(edges[0])
    scale = 1 << n
    universe = sorted(set().union(*edges))
    clauses = list(product(edges, (-1, 1)))
    weight = imbalance = square = variation = 0
    alive_weight = Counter()
    joint_weight = Counter()
    short_weight = Counter()
    short_full = Counter()
    types = Counter()
    num_paths = 1 << len(universe)
    for colors in product((-1, 1), repeat=len(universe)):
        assigned = set()
        signs = dict(zip(universe, colors))
        d = 0
        q = 0
        losses = Counter()
        while True:
            load = Counter()
            active = {}
            for i, (e, sign) in enumerate(clauses):
                if all(signs[v] == sign for v in assigned & e):
                    unassigned = e - assigned
                    active[i] = (unassigned, scale >> len(unassigned))
                    for v in unassigned:
                        load[v] += active[i][1]
            assert d == sum(clauses[i][1] * w for i, (_, w) in active.items())
            if q >= cut or not load or max(load.values()) <= scale // 2:
                break
            v = min(load, key=lambda z: (-load[z], z))
            assigned.add(v)
            d += signs[v] * load[v]
            q += load[v] ** 2
            for i, (e, sign) in enumerate(clauses):
                if v in e:
                    losses[i] += sign * signs[v] * load[v]
        types[len(assigned)] += 1
        weight += sum(w for _, w in active.values())
        imbalance += d
        square += d * d
        variation += q
        for i, (U, w) in active.items():
            e, sign = clauses[i]
            alive_weight[i] += w
            if n - len(U) >= 2:
                short_weight[i] += w
                if all(signs[v] == sign for v in e):
                    short_full[i] += scale
                    assert losses[i] > (n - len(U)) * (scale // 2)
            for j, (V, _) in active.items():
                joint_weight[i, j] += scale**2 >> len(U | V)
    assert weight == num_paths * len(clauses)
    assert imbalance == 0 and square == variation
    assert all(alive_weight[i] == num_paths for i in range(len(clauses)))
    assert short_weight == short_full
    for (i, j), total in joint_weight.items():
        size = len(clauses[i][0] | clauses[j][0])
        assert total <= num_paths * (scale**2 >> size)
    print(len(edges), cut, num_paths, sorted(types.items()))


def pair_identity():
    # Ternary states 0,+1,-1 for free and the two assigned signs.
    # At p=1/3 all three states have the same probability.
    p = Fraction(1, 3)
    a = Fraction(9, 16)
    checks = 0
    for m, l, u in product(range(4), repeat=3):
        if u > min(m, l):
            continue
        U = set(range(m))
        V = set(range(m - u, m - u + l))
        for sign in (-1, 1):
            total = 0
            for outcome in product((0, -1, 1), repeat=len(U | V)):
                if any(outcome[v] == -1 for v in U) or any(
                    outcome[v] == -sign for v in V
                ):
                    continue
                S = {v for v, c in enumerate(outcome) if c == 0}
                total += len(S & U & V) * a ** (len(S & U) + len(S & V))
            expected = total * Fraction(1, 3 ** len(U | V))
            formula = 0
            if u:
                same = int(sign == 1)
                formula = (
                    u
                    * p
                    * a**2
                    * (same * (1 - p) / 2 + p * a**2) ** (u - 1)
                    * ((1 - p) / 2 + p * a) ** (m + l - 2 * u)
                )
            assert expected == formula
            checks += 1
    print("pair identities", checks)


if __name__ == "__main__":
    fano = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    mixed = [
        {0, 1, 2, 3},
        {1, 2, 3, 4},
        {2, 3, 4, 5},
        {1, 4, 5, 6},
        {0, 2, 5, 6},
        {1, 2, 5, 6},
        {0, 1, 2, 5},
        {0, 1, 3, 4},
        {0, 3, 4, 6},
    ]
    for family in (fano, mixed):
        for cut in (85, 235, 10**6):
            run_family(family, cut)
    pair_identity()
