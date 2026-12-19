"""Small exact audits for the BEC clique and weighted-cycle gain formulas.

Run: python3 research/bec-block-coset-verify.py
This is supplementary to the written arguments, not a general proof.
"""

from itertools import combinations, permutations, product


def check_symmetric_group_cliques():
    group = tuple(permutations(range(3)))

    def mul(a, b):
        return tuple(a[b[i]] for i in range(3))

    def inv(a):
        return tuple(a.index(i) for i in range(3))

    def parity(a):
        return sum(a[i] > a[j] for i in range(3) for j in range(i + 1, 3)) % 2

    differences = {(a, b): mul(b, inv(a)) for a, b in product(group, repeat=2)}
    edges = tuple(combinations(range(4), 2))
    checked = 0
    for phase in product(range(2), repeat=4):
        lists = [tuple(a for a in group if parity(a) == bit) for bit in phase]
        attained = {
            tuple(differences[z[i], z[j]] for i, j in edges)
            for z in product(*lists)
        }
        possible = [
            tuple(a for a in group if parity(a) == (phase[i] ^ phase[j]))
            for i, j in edges
        ]
        for forbidden in product(*possible):
            balanced = forbidden in attained
            feasible = any(
                all(a != b for a, b in zip(forbidden, candidate))
                for candidate in attained
            )
            assert balanced != feasible, (phase, forbidden)
            checked += 1
    assert checked == 11_664
    return checked


def check_weighted_cycles():
    kernel = (0, 2, 4, 6)
    sets = tuple(frozenset(s) for s in combinations(kernel, 2))
    cosets = ({0, 4}, {2, 6})
    totals = []
    for n in (3, 4):
        attained = {
            tuple((z[(i + 1) % n] - z[i]) % 8 for i in range(n))
            for z in product(kernel, repeat=n)
        }
        checked = 0
        for forbidden in product(sets, repeat=n):
            feasible = any(
                all(a not in b for a, b in zip(candidate, forbidden))
                for candidate in attained
            )
            fibre = all(m in cosets for m in forbidden)
            closes = sum(min(m) + 2 for m in forbidden) % 4 == 0
            assert feasible == (not fibre or closes), (n, forbidden)
            checked += 1
        totals.append(checked)
    assert totals == [216, 1296]
    return totals


if __name__ == "__main__":
    print(f"All {check_symmetric_group_cliques()} all-active S3 clique cases passed.")
    print(f"Weighted cyclic examples passed (triangles, squares): {check_weighted_cycles()}.")
