"""Finite diagnostics for GROWING.md, using only the Python standard library.

The example exercises one prerequisite system. No claim about asymptotic
existence of cores or estimates for arbitrary families follows from it.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def subsets(values, size):
    return (frozenset(s) for s in combinations(sorted(values), size))


def example():
    r = 4
    groups, parents = [], []
    levels = []
    cores, kept = {}, {}
    exceptional = defaultdict(set)

    def ideals(j):
        return [s for s in subsets(range(len(groups)), j)
                if all(parents[v] <= s for v in s)]

    # The labels 5 and 10 occur in both first extensions of the root.
    # Label 11 occurs in two extensions of the same one-node ideal.
    # Label 13 has incomparable two-node prerequisites with empty intersection.
    extra = {(): {0, 1, 2, 3}, (0,): {4, 5, 6, 10}, (1,): {5, 7, 8, 10},
             (0, 1): {9, 11, 14}, (0, 2): {11, 12, 13}, (1, 3): {13, 15, 16}}
    for j in range(r):
        pool = {}
        level = ideals(j)
        levels.append(level)
        for a in level:
            older = set().union(*(w for s, w in cores.items() if s < a))
            new = extra.get(tuple(sorted(a)), set())
            if j == 3:
                new = {17 + sum(a) % 4}
            cores[a] = older | new
            pool[a] = cores[a] - older

        # Frequency cutoffs 2**d. Make every deletion before forming any
        # node of the new level. Different levels contribute to the same Z.
        deleted = {}
        for s in cores:
            if len(s) >= j:
                continue
            counts = Counter(x for a in level if s < a for x in pool[a])
            deleted[s] = {x for x, n in counts.items()
                          if n >= 2**(j-len(s)) and x not in cores[s]}
            exceptional[s].update(deleted[s])
        for a in level:
            kept[a] = pool[a] - set().union(*(z for s, z in deleted.items() if s < a))
            ordered = sorted(kept[a])
            for i in range(0, len(ordered), 2):
                parents.append(a)
                groups.append(set(ordered[i:i+2]))
        for s in deleted:
            counts = Counter(x for a in level if s < a for x in kept[a])
            assert max(counts.values(), default=0) < 2**(j-len(s))
    assert {5, 10} <= exceptional[frozenset()]
    assert 11 in exceptional[frozenset([0])]
    assert sum(13 in u for u in kept.values()) == 2

    def union(s):
        return set().union(*(groups[v] for v in s))

    targets = ideals(r)
    target_unions = [union(s) for s in targets]
    candidates = list(subsets(set().union(*cores.values()), r))
    survivors = []
    for e in candidates:
        for a, core in cores.items():
            rest = e - union(a)
            if len(rest) < r-len(a):
                break
            if len(rest) == r-len(a) and (not rest & core or rest & exceptional[a]):
                break
        else:
            assert any(e <= u for u in target_unions)
            survivors.append(e)
    assert survivors and any(13 in e for e in survivors)
    print("Candidate four-sets, survivors, covering ideals",
          len(candidates), len(survivors), len(targets))

    # For every possible set of matches verify the activation law, the
    # union versus sum estimate, and the first-crossing argument.
    n = len(groups)
    assert 5 <= n <= 16
    total = repeated = overloaded = 0
    for mask in range(1 << n):
        hits = {v for v in range(n) if mask & (1 << v)}
        active = [s for s in kept if s <= hits]
        dup = sum(len(kept[a] & kept[b]) for a, b in combinations(active, 2))
        merged = set().union(*(kept[s] for s in active))
        assert sum(len(kept[s]) for s in active) <= len(merged) + dup
        repeated += bool(dup)
        eligible = 0
        selected = set()
        for v in range(n):
            if not parents[v] <= selected:
                continue
            eligible += len(groups[v])
            if v in hits:
                if sum(len(groups[t]) for t in selected) + len(groups[v]) > 7:
                    early = [s for s in kept if s <= selected]
                    bound = len(set().union(*(cores[s] for s in early))) + dup
                    assert eligible <= bound
                    overloaded += 1
                    break
                selected.add(v)
        else:
            assert selected == {v for v in hits if parents[v] <= hits}
        total += 1
    assert repeated and overloaded
    print("Match patterns, positive duplicate counts, first crossings", total, repeated, overloaded)

    # Check the polynomial construction with an odd composite modulus
    # coprime to every nonzero column difference. Include repeated columns.
    modulus = 25
    values = {(x, t): (x*t) % modulus for x in range(r) for t in range(modulus)}
    seen = set()
    for a, b, c, d in product(range(modulus), repeat=4):
        row = tuple((values[x, (values[x, (values[x, a]+b) % modulus]+c) % modulus]+d)
                    % modulus for x in range(r))
        seen.add(row)
    assert len(seen) == modulus**r
    direct = interpolated = 0
    for shift in range(n):
        columns = [(v + v//3 + shift*(v//4)) % r for v in range(n)]
        heights = [(v*v+v+3*shift) % modulus for v in range(n)]
        for s in targets:
            if len({columns[v] for v in s}) < r:
                direct += 1
            else:
                row = tuple(heights[v] for v in sorted(s, key=columns.__getitem__))
                assert row in seen
                hits = {v for v in range(n) if heights[v] == row[columns[v]]}
                assert s <= {v for v in hits if parents[v] <= hits}
                interpolated += 1
    assert direct and interpolated
    print("Height vectors, direct and interpolated cases", len(seen), direct, interpolated)


def estimates():
    for j in range(1, 501):
        eta = Q(j, 10000)
        lower = eta*(1-eta) - (1+2*eta)*(eta+eta**2)/(1+6*eta)
        assert lower >= eta**2
    count = 0
    for r in range(1, 8):
        for k in range(r, 100):
            for t in range(r, k+1):
                p = k**r // t**r
                assert p*comb(t, r) < comb(k+t, r)
                count += 1
    print("Tail inequalities and complete-family checks", 500, count)


if __name__ == "__main__":
    example()
    estimates()
