"""Independent finite checks of the vector bound in PROJECTION.md.

Enumerate inclusion-minimal systems meeting the hypotheses, using three
directions and up to two binary pairs. Test the conclusion by subset
search, without using the projection recurrence.
"""

from itertools import combinations, product
from math import comb


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def minimal_systems(clauses, selected, available):
    # Every chosen test must still be the sole hit of some clause.
    private = 0
    branch = None
    for clause in clauses:
        hit = clause & selected
        if not hit:
            options = clause & available
            if not options:
                return
            if branch is None or options.bit_count() < branch.bit_count():
                branch = options
        elif hit & (hit - 1) == 0:
            private |= hit
    if private != selected:
        return
    if branch is None:
        yield selected
        return
    # Split according to the first hit on the chosen unsatisfied clause.
    for bit in bits(branch):
        available ^= bit
        yield from minimal_systems(clauses, selected | bit, available)


def check(n, s):
    colors = range(3)
    pairs = [(1 << (2*i), 2 << (2*i)) for i in range(n)]
    words = [sum(w) for w in product(*pairs)]
    tests = [(sum(t), c) for t in product(*[(0, a, b) for a, b in pairs])
             for c in colors]

    def avoiding(a, forbidden):
        return sum(1 << i for i, (t, c) in enumerate(tests)
                   if not a & t and c != forbidden)

    clauses = set()
    for a in range(1 << (2*n)):
        if a.bit_count() <= n-s:
            # Rank two iff every forbidden color can be avoided.
            clauses.update(avoiding(a, c) for c in colors)
        elif a.bit_count() == n-s+1:
            clauses.add(avoiding(a, None))

    at_word = [[sum(1 << i for i, (t, d) in enumerate(tests)
                    if not t & w and d == c) for c in colors] for w in words]

    def cost(subset):
        return subset.bit_count() + sum(
            max(0, 2 - sum(bool(mask & subset) for mask in row))
            for row in at_word)

    # Count walks directly, including the starting height.
    bound = 0
    for steps in product((-1, 1), repeat=n+1):
        h = s+1
        for step in steps:
            h += step
            if h < 0:
                break
        else:
            bound += 1
    count = 0
    for system in minimal_systems(sorted(clauses), 0, (1 << len(tests))-1):
        count += 1
        for size in range(min(system.bit_count(), bound), -1, -1):
            if any(cost(sum(sub)) <= bound for sub in combinations(bits(system), size)):
                break
        else:
            raise AssertionError((n, s, system, bound))
    assert count
    print(f"n={n} s={s} bound={bound} minimal systems={count}")


def sharpness(r):
    p = (r+1)//2
    edges = [(c, frozenset(t)) for c, k in [(0, p), (1, r+1-p)]
             for t in combinations(range(r), k)]
    assert len(edges) == comb(r+1, p)
    for c, t in edges:
        word = [1-c if i in t else c for i in range(r)]
        missed = [(d, u) for d, u in edges if all(word[i] != d for i in u)]
        assert missed == [(c, t)]


if __name__ == "__main__":
    for n in (1, 2):
        for s in range(-1, n+3):
            check(n, s)
    for r in range(2, 11):
        sharpness(r)
    print("All deletion witnesses checked for r=2 through 10.")
