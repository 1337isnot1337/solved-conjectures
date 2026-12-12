"""Finite checks for the separator proof. Run with Python 3.10 or newer."""

from itertools import combinations
from math import comb
from random import Random


def require(test, data):
    if not test:
        raise ValueError(data)


def subsets(points, k):
    return {frozenset(c) for c in combinations(sorted(points), k)}


def antichains(candidates):
    """All intersecting antichains, including the empty one."""
    yield ()
    for i, a in enumerate(candidates):
        rest = [b for b in candidates[i + 1:] if (a & b) and not a <= b]
        for ac in antichains(rest):
            yield (a,) + ac


def separator_checks():
    count = tests = 0
    for s in range(1, 6):
        levels = [subsets(range(s), k) for k in range(s + 1)]
        all_sets = [b for level in levels[1:] for b in sorted(level, key=sorted)]
        profiles = set()
        for antichain in antichains(all_sets):
            count += 1
            a = tuple(sum(any(g <= b for g in antichain) for b in level)
                      for level in levels)
            profiles.add(a)
        for a in profiles:
            for k in range(1, s + 1):
                for m in range(max(s, 2 * k), 2 * k + 10):
                    lifted = sum(a[t] * comb(m - s, k - t) for t in range(k + 1))
                    require(lifted * comb(s - 1, k - 1) <= a[k] * comb(m - 1, k - 1),
                            (s, a, k, m))
                    tests += 1
    return count, tests


def tree_checks():
    """Build clique trees by adding new vertices at each edge.

    Distinct branches can reuse colors of a separator. Compare duplicate
    images against actual repeated cliques at each merge of a leaf.
    """
    rng = Random(125348)
    checks = cases = virtual = 0
    for k in (2, 3, 4):
        for m in (2 * k, 2 * k + 1):
            for trial in range(32):
                nodes = [frozenset(range(m))]
                parent = [-1]
                colors = list(range(m))
                for i in range(1, 3 + trial % 5):
                    j = rng.randrange(i)
                    n = rng.randint(max(0, k - 2), m - 1)
                    shared = frozenset(rng.sample(sorted(nodes[j]), n))
                    extra = set(range(len(colors), len(colors) + m - n))
                    remaining = sorted(set(range(m)) - {colors[x] for x in shared})
                    rng.shuffle(remaining)
                    colors.extend(remaining)
                    parent.append(j)
                    nodes.append(shared | extra)
                faces = set().union(*(subsets(b, k) for b in nodes))
                order = sorted(faces, key=sorted)
                rng.shuffle(order)
                selected = set()
                for a in order:
                    if all(a & b for b in selected):
                        selected.add(a)
                largest = max(sum(x in a for a in faces) for x in range(len(colors)))
                require(len(selected) <= largest, (nodes, selected))
                cases += 1

                def image(a):
                    return frozenset(colors[x] for x in a)

                groups = [{a for a in selected if a <= n} for n in nodes]
                for i in reversed(range(1, len(nodes))):
                    j = parent[i]
                    sep = nodes[i] & nodes[j]
                    left, right = groups[i], groups[j]
                    dup = {image(a) for a in left} & {image(a) for a in right}
                    actual = left & right
                    traces = set()
                    for support in dup:
                        t = frozenset(x for x in sep if colors[x] in support)
                        require(t and all(t & a for a in selected), (nodes, t, selected))
                        if len(t) == k:
                            require(t in actual, (nodes, t, actual))
                        else:
                            traces.add(t)
                        if any((a & sep) != t for a in left | right if image(a) == support):
                            virtual += 1
                    capacity = sum(comb(m - len(sep), k - len(t)) for t in traces)
                    require(0 <= len(dup) - len(actual) <= capacity, (nodes, i))
                    groups[j] |= left
                    checks += 1
                require(groups[0] == selected, nodes)
    require(virtual > 0, "no separator colors reused")
    return cases, checks, virtual


if __name__ == "__main__":
    print("antichains, binomial comparisons", separator_checks())
    print("sampled trees, merges, duplicate supports with reused colors", tree_checks())
