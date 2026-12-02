from itertools import combinations, permutations, product
from random import Random


def incidence_has_cycle(supports):
    parent = {}

    def root(v):
        while v != parent.setdefault(v, v):
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    for i, group in enumerate(supports):
        for v in group:
            a, b = root(("t", i)), root(("v", v))
            if a == b:
                return True
            parent[b] = a
    return False


def witness(supports, copies=3):
    # With a 4-uniform label, two chords per label is the absolute maximum.
    # Test every cyclic order of base points and match its gaps to usable labels.
    universe = sorted(set().union(*supports))
    for k in range(4, len(universe) + 1):
        for base in combinations(universe, k):
            bs = set(base)
            labels = [f for f in supports if f <= bs for _ in range(copies)]
            if len(labels) < k:
                continue
            pairs = {
                xy: [i for i, f in enumerate(labels) if set(xy) <= f]
                for xy in combinations(base, 2)
            }
            for perm in permutations(base[1:]):
                if perm[0] > perm[-1]:
                    continue
                order = (base[0],) + perm
                slots = [
                    pairs[tuple(sorted((a, b)))]
                    for a, b in zip(order, order[1:] + order[:1])
                ]
                slots.sort(key=len)
                used = {}

                def augment(j, seen):
                    for lab in slots[j]:
                        if lab in seen:
                            continue
                        seen.add(lab)
                        if lab not in used or augment(used[lab], seen):
                            used[lab] = j
                            return True
                    return False

                if all(augment(j, set()) for j in range(k)):
                    return True
    return False


count = 0
for v in (4, 5, 6):
    sets = list(map(frozenset, combinations(range(v), 4)))
    for k in range(min(len(sets), 3) + 1):
        for family in combinations(sets, k):
            assert incidence_has_cycle(family) == witness(family)
            count += 1
rng = Random(642)
for _ in range(70):
    v = rng.randrange(6, 9)
    sets = list(map(frozenset, combinations(range(v), 4)))
    family = rng.sample(sets, rng.randrange(1, 5))
    assert incidence_has_cycle(family) == witness(family)
    count += 1
triangle = [frozenset(f) for f in [(0, 1, 3, 4), (1, 2, 5, 6), (2, 0, 7, 8)]]
assert witness(triangle) and not witness(triangle, 2)
# The explicit cubic graph has three components after deleting x,y.
from collections import defaultdict

B = defaultdict(set)


def edge(u, v):
    B[u].add(v)
    B[v].add(u)


def components(removed):
    todo = set(B) - removed
    count = 0
    while todo:
        count += 1
        stack = [todo.pop()]
        while stack:
            v = stack.pop()
            nexts = B[v] & todo
            todo -= nexts
            stack.extend(nexts)
    return count


for i in range(3):
    for j, k in product(range(3), repeat=2):
        if (j, k) != (0, 0):
            edge((i, "l", j), (i, "r", k))
    edge("x", (i, "r", 0))
    edge("y", (i, "l", 0))
assert len(B) == 20 and components(set()) == 1
assert {len(n) for n in B.values()} == {3}
assert components({"x", "y"}) == 3
print(
    count,
    "families and loose triangle checked; verified cubic separator on 20 vertices",
)
