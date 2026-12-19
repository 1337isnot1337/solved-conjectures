"""Optional rational checks for the quadratic packing argument."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import ceil, comb, factorial, perm


def witness_example():
    """One low vertex and two edges with disjoint high pairs in a 100-vertex host."""
    n, r = 100, 3
    vertices = range(n)
    special = ({0, 1}, {2, 3}, {4, 5})
    missing = {
        e for e in combinations(vertices, r)
        if any(pair.issubset(e) for pair in special)
    }
    rho = Q(len(missing), comb(n, r))
    pair_count = Counter(pair for e in missing for pair in combinations(e, 2))
    link_count = Counter(i for e in missing for i in e)
    probs = {
        (i, j): Q(pair_count[min(i, j), max(i, j)], n - 2)
        for i, j in permutations(vertices, 2)
    }
    assert sum(probs.values()) / perm(n, 2) == rho
    for i in vertices:
        link = Q(link_count[i], comb(n - 1, 2))
        assert sum(probs[i, j] for j in vertices if i != j) == (n - 1) * link

    levels = defaultdict(list)
    for pair, p in probs.items():
        if not p:
            continue
        j = 0
        while (2 ** (j + 1)) * p <= 1:
            j += 1
        assert Q(1, 2 ** (j + 1)) < p <= Q(1, 2**j)
        levels[j].append(pair)
    assert set(levels) == {0, 5, 6}
    b = 4**r
    m = 16 * b
    eta = Q(1, 64 * r * 8 * (r + 1))
    weights = Counter()
    atoms = set()
    for j, pairs in levels.items():
        beta = Q(len(pairs), perm(n, 2))
        assert beta <= 2 ** (j + 1) * rho
        s = ceil(2 * m * beta + eta * Q(2**j, (j + 1) ** 2))
        for i in vertices:
            hit = Q(sum(i in pair for pair in pairs), perm(n, 2))
            link = Q(link_count[i], comb(n - 1, 2))
            assert hit <= Q(2, n) * 2 ** (j + 1) * link
        if j != 0:
            assert s > 2
            continue
        assert s == 2
        atoms = {p + q for p, q in product(pairs, repeat=2) if set(p).isdisjoint(q)}
        assert len(atoms) == 24
        atom_weight = Q(2**4, perm(n, 4))
        assert len(atoms) * atom_weight <= (b * beta) ** 2
        for atom in atoms:
            for i in atom:
                weights[i] += atom_weight
        assert max(weights.values()) <= len(atoms) * atom_weight <= Q(1, 16)

    # Given avoidance, compare the law of the first pair with its original law.
    first = Counter(atom[:2] for atom in atoms)
    remaining = perm(n, 4) - len(atoms)
    marginals = {
        pair: Q(perm(n - 2, 2) - first[pair], remaining) for pair in probs
    }
    assert sum(marginals.values()) == 1
    assert max(marginals.values()) <= Q(2**2, perm(n, 2))
    assert sum(marginals[pair] * p for pair, p in probs.items()) <= 2**2 * rho
    return len(atoms)


def check_group_coloring():
    checked = 0
    for r in (3, 4, 5):
        for k in (1, 2, 3, 5):
            high = set(range(10))
            pair_count = Counter()
            edges = []
            for e in combinations(range(13), r):
                if 12 not in e or len(high.intersection(e)) < 2:
                    continue
                if any(pair_count[p] >= k for p in combinations(e, 2)):
                    continue
                edges.append(set(e))
                pair_count.update(combinations(e, 2))
            assert edges
            for v in (10, 11, 12):
                groups = []
                for e in edges:
                    if v not in e:
                        continue
                    part = high & e
                    for g in groups:
                        if all(part.isdisjoint(previous) for previous in g):
                            g.append(part)
                            break
                    else:
                        groups.append([part])
                assert len(groups) <= r * k + 1
                for group in groups:
                    assert len(set.union(*group)) == sum(map(len, group))
                checked += len(groups)
    return checked


def check_factorials():
    # Test the extremal real value a=s/M in the inequality for other choices.
    for s in range(2, 201):
        assert Q(s, 16) ** (s - 1) / factorial(s - 1) <= Q(1, 2 ** (s - 1))
    for j in range(20, 201):
        assert 2**j >= (j + 1) ** 4


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"Checked {witness_example()} forbidden assignments and their avoidance law.")
    print(f"Checked {check_group_coloring()} groups in bounded pair-degree examples.")
    check_factorials()
    print("Factorial and dyadic examples passed.")
