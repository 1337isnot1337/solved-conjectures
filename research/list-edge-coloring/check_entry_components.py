"""Check the separation example for ENTRY-COMPONENTS.md. Standard Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations

Q = set(range(4))
# At turn e the next triangle edge is preferred to the link, then e.
LINKS = [(1, 3), (4, 6), (7, 9), (10, 0), (2, 8), (5, 11)]
OMIT = [2, 1, 3, 3, 0, 2, 1, 0, 3, 0, 1, 2, 2, 3, 2, 0, 0, 1]


def successor(e):
    return 3*(e//3) + (e+1) % 3


def example():
    orders = {}
    for link, turns in enumerate(LINKS, 12):
        for e in turns:
            orders[e] = (successor(e), link, e)
    assert len(orders) == 12
    ends = [{v for v in orders if e in orders[v]} for e in range(18)]
    assert all(len(pair) == 2 for pair in ends)
    assert len(set(map(frozenset, ends))) == 18
    reached = {0}
    for _ in orders:
        for pair in ends:
            if reached & pair:
                reached |= pair
    assert len(reached) == 12
    arcs = {(worse, better) for order in orders.values()
            for better, worse in combinations(order, 2)}
    return orders, arcs


def components(lists, arcs):
    states = {(e, c): set() for e, colors in enumerate(lists) for c in colors}
    for e, f in arcs:
        for c, d in permutations(lists[e] & lists[f], 2):
            states[e, c].add((f, d))

    def reachable(v):
        seen, todo = {v}, [v]
        while todo:
            for w in states[todo.pop()] - seen:
                todo.append(w)
                seen.add(w)
        return seen

    reach = {v: reachable(v) for v in states}
    part = {v: frozenset(w for w in reach[v] if v in reach[w]) for v in states}
    print("Component sizes:", sorted(map(len, set(part.values()))))
    for e, f in arcs:
        for c, d in combinations(lists[e] & lists[f], 2):
            assert len({part[e, c], part[e, d], part[f, c], part[f, d]}) > 1


def color(orders, lists):
    # Direct list search, independent of the transition test.
    neighbors = [set().union(*(set(row) for row in orders.values() if e in row)) - {e}
                 for e in range(len(lists))]
    answer = {}

    def search():
        if len(answer) == len(lists):
            return True
        options = {e: colors - {answer[f] for f in neighbors[e] if f in answer}
                   for e, colors in enumerate(lists) if e not in answer}
        e = min(options, key=lambda i: len(options[i]))
        for c in sorted(options[e]):
            answer[e] = c
            if search():
                return True
            del answer[e]
        return False

    assert search()
    assert all(answer[e] in colors for e, colors in enumerate(lists))
    assert all(len({answer[e] for e in order}) == 3 for order in orders.values())
    return [answer[i] for i in range(len(lists))]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable checks.")
    orders, arcs = example()
    lists = [Q - {c} for c in OMIT]
    assert Counter(e for e, f in arcs) == {e: 2 for e in range(18)}
    assert all(len(lists[e] & lists[f]) == 2 for e, f in arcs)
    for e in range(18):
        assert lists[e] == set().union(*(lists[e] & lists[f] for u, f in arcs if e == u))
    for c in Q:
        for e in range(3*c, 3*c+3):
            assert c in lists[e] and (e, successor(e)) in arcs
    components(lists, arcs)
    print("Ordinary:", color(orders, [set(range(3)) for _ in lists]))
    print("From lists:", color(orders, lists))
