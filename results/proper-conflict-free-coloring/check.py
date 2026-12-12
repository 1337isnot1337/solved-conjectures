"""Small exact checks for the proper h-conflict-free coloring proofs. Python 3.10+."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def singleton_probabilities():
    """Integrate priorities without using the proof's sufficient event.

    With Q=5 the cutoff is inactive. For a prescribed independent set to
    consist of winners, the least priority in the union of the comparisons
    must belong to one of the prescribed vertices. After fixing that first
    vertex, the other comparisons have uniform relative order again.
    """
    n = q = 5
    edges = list(combinations(range(n), 2))
    tests = 0
    minimum = Fraction(1)
    for mask in range(1 << len(edges)):
        neighbors = [set() for _ in range(n)]
        for i, (x, y) in enumerate(edges):
            if mask >> i & 1:
                neighbors[x].add(y)
                neighbors[y].add(x)
        for x in range(n):
            for i in range(q - len(neighbors[x])):
                neighbors[x].add((x, i))  # a private comparison
        p = {0: Fraction(1)}
        for s in range(1, 1 << n):
            vertices = {x for x in range(n) if s >> x & 1}
            others = set().union(*(neighbors[x] for x in vertices))
            if vertices & others:
                p[s] = Fraction(0)
            else:
                p[s] = sum(p[s ^ (1 << x)] for x in vertices) / len(vertices | others)
            if s.bit_count() == 1:
                assert p[s] == Fraction(1, q + 1)
        for t in range(1, 1 << n):
            # On k winners the sum of (-1)^(j-1) j over j-subsets is [k=1].
            s = t
            hits = 0
            while s:
                hits += (-1)**(s.bit_count()-1) * s.bit_count() * p[s]
                s = (s - 1) & t
            ratio = hits * q / t.bit_count()
            assert Fraction(1, 100) < ratio <= 1
            minimum = min(ratio, minimum)
            tests += 1
    print("Padded graphs and tests:", tests, "minimum Q P(one) / size:", minimum)


def erasures():
    # Include a triple of one color as well as two disjoint equal pairs.
    n = 6
    edges = list(combinations(range(n), 2))
    traces = 0
    for coloring in product(range(3), repeat=n):
        equal = [set(e) for e in edges if coloring[e[0]] == coloring[e[1]]]
        supports = {frozenset(e | f) for e, f in combinations(equal, 2)}
        masks = [sum(1 << v for v in s) for s in supports]
        unions = {0}
        for mask in masks:
            unions |= {u | mask for u in unions if not u & mask}
        for erased in unions:
            if any(not erased & mask for mask in masks):
                continue
            rest = [c for i, c in enumerate(coloring) if not erased >> i & 1]
            counts = Counter(rest)
            assert sum(t * (t-1) // 2 for t in counts.values()) <= 1
            traces += 1
    print("Colorings with a maximal erasure choice:", traces)


def new_colors(prefix):
    # Restricted growth strings enumerate all equality patterns.
    return range(max(prefix, default=-1) + 2)


def singletons(word):
    return {x for x, f in Counter(word).items() if f == 1}


def complete_small(prefix, size, h, locked=()):
    counts = Counter(prefix)
    if not locked and len(singletons(prefix)) >= h:
        locked = tuple(sorted(singletons(prefix))[:h])
    if len(prefix) == size:
        assert len(singletons(prefix)) >= h
        return 1
    blocked = set(locked) if locked else set(counts)
    assert len(blocked) <= h
    return sum(complete_small(prefix + (x,), size, h, locked)
               for x in new_colors(prefix) if x not in blocked)


def small_sets():
    trials = 0
    for h in range(1, 6):
        for size in range(h+2, h+6):
            for used in range(size+1):
                trials += complete_small(tuple(range(used)), size, h)
                for i in range(used-1):
                    trials += complete_small(tuple(range(used-1)) + (i,), size, h)
    print("Small-set completions:", trials)


def designate(h, old, word, flags, locked):
    assert set(locked) <= singletons(word)
    assert set(locked).isdisjoint(old)
    if not flags:
        assert len(locked) == h
        return 1
    n = 0
    for x in new_colors(old + word):
        if x in locked or (flags[0] and x in old):
            continue
        add = len(locked) < h and x not in old
        n += designate(h, old, word + (x,), flags[1:],
                       locked + (x,) if add else locked)
    return n


def exceptional_sets():
    trials = 0
    for h in range(1, 5):
        for d in range(h, h+3):
            for positions in combinations(range(d), h):
                flags = tuple(i in positions for i in range(d))
                for r in range(4):
                    trials += designate(h, tuple(range(r)), (), flags, ())
    print("Designated-neighbor completions:", trials)


def check():
    singleton_probabilities()
    erasures()
    small_sets()
    exceptional_sets()


if __name__ == "__main__":
    check()
