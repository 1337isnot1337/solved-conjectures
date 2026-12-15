"""Small direct checks for OFFLINE.md. Standard library only."""
from itertools import combinations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def adjacent(edges):
    return [set(j for j, f in enumerate(edges) if j != i and e & f)
            for i, e in enumerate(edges)]


def colorable(adj, lists):
    # An independent search using only conflicts and available colors.
    remaining = {i: set(s) for i, s in enumerate(lists)}

    def search():
        if not remaining:
            return True
        i = min(remaining, key=lambda j: (len(remaining[j]), j))
        choices = remaining.pop(i)
        for c in sorted(choices):
            changed = [j for j in adj[i] if j in remaining and c in remaining[j]]
            for j in changed:
                remaining[j].remove(c)
            if search():
                return True
            for j in changed:
                remaining[j].add(c)
        remaining[i] = choices
        return False

    return search()


def test(cycles, lists):
    q = set().union(*lists)
    rounds = 0
    while q:
        keep = set()
        for cyc in cycles:
            shared = q.intersection(*(lists[i] for i in cyc))
            if shared and all(len(q & lists[i] & lists[j]) >= 2
                              for i, j in zip(cyc, cyc[1:] + cyc[:1])):
                keep.update(shared)
        if q == keep:
            return False, rounds
        rounds += 1
        q = keep
    return True, rounds


def bundles(sizes, palette):
    # A cyclic sequence of odd length with parallel edges at each step.
    # Every vertex prefers its outgoing bundle to its incoming bundle.
    # Within a bundle the outgoing end prefers increasing indices, the
    # incoming end decreasing ones. Every member sends an arc to each
    # other member of its bundle and the entire next bundle.
    n = len(sizes)
    require(n >= 3 and n % 2, "expected an odd cycle")
    edges, groups, choices = [], [], []
    for u, count in enumerate(sizes):
        groups.append(tuple(range(len(edges), len(edges) + count)))
        budget = count + sizes[(u + 1) % n]
        opts = tuple(map(set, combinations(range(palette), budget)))
        require(opts, "invalid palette")
        for _ in range(count):
            edges.append({u, (u + 1) % n})
            choices.append(opts)
    adj = adjacent(edges)
    # The only simple cycles of odd length choose one edge per bundle.
    cycles = list(product(*groups))
    accepted = multi = bad = 0
    for assignment in product(*choices):
        ok, rounds = test(cycles, assignment)
        truth = colorable(adj, assignment)
        require(not ok or truth, (sizes, assignment))
        accepted += ok
        multi += ok and rounds > 1
        bad += not truth
    print(sizes, prod(map(len, choices)), "tested,", accepted, "accepted,",
          multi, "accepted in multiple rounds,", bad, "uncolorable")
    return multi, bad


def example():
    lines = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    edges, lists = [], []
    for i in range(7):
        x, y, u, v = range(4 * i, 4 * i + 4)
        edges.extend([{x, u}, {u, v}, {v, x}, {y, u}, {y, v}])
        lists.extend([s for s in lines if i in s] + [s for s in lines if i not in s][:2])
        require(set.intersection(*lists[-5:-2]) == {i}, "triangle")
    for i in range(7):
        edge = {4 * i + 1, 4 * ((i + 1) % 7)}
        lists.append(next(s for s in lines if all(s != lists[j] for j, e in
                                                  enumerate(edges) if e & edge)))
        edges.append(edge)
    adj = adjacent(edges)
    require(len(edges) == 42 and all(len(a) == 4 for a in adj), "size")
    require(all(len(lists[i] & lists[j]) == 1 for i, a in enumerate(adj)
                for j in a), "intersection")
    require(colorable(adj, lists), "explicit instance")
    print("42 edges, seven nonbipartite supports, all intersections one, colorable")


if __name__ == "__main__":
    example()
    runs = [bundles(s, p) for s, p in [((1, 1, 1), 3), ((1,) * 5, 3),
                                       ((2, 1, 1), 4), ((2, 2, 1), 4)]]
    require(sum(bad for _, bad in runs) == 82, "negative cases")
    lists = [{0, 1, 2}, {0, 1, 3}, {0, 2, 3}]
    require(test([(0, 1, 2)], lists) == (True, 2), "two-round erasure")
    require(colorable(adjacent([{0, 1}, {1, 2}, {2, 0}]), lists), "triangle")
    print("two-round erasure on a triangle checked")
