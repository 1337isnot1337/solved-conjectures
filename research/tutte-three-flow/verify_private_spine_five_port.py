"""Check the five-wire section with a triangle and a private spine source."""

from collections import defaultdict, deque
from itertools import permutations, product
from random import Random

from verify_two_source_diamond_transfers import DIAMOND, TRIANGLE, route


def reach(arcs, used, source):
    parent = {source: None}
    todo = deque([source])
    while todo:
        start = todo.popleft()
        for i in used:
            v, w = arcs[i]
            if v == start and w not in parent:
                parent[w] = i
                todo.append(w)
    return parent


def path_to(arcs, used, source, target):
    parent = reach(arcs, used, source)
    path = []
    while target != source:
        i = parent[target]
        path.append(i)
        target = arcs[i][0]
    return path


def signed_paths(arcs, targets, signs):
    used = route(arcs, [0], targets)
    values = {}
    for target, sign in zip(targets, signs):
        path = path_to(arcs, used, 0, target)
        for i in path:
            values[i] = sign
            used.remove(i)
    return values


def check(arcs, count_diamonds):
    sites = list(range(2, 2 + count_diamonds))
    x, left, right = range(2 + count_diamonds, 5 + count_diamonds)
    ins, outs = defaultdict(list), defaultdict(list)
    for i, (v, w) in enumerate(arcs):
        outs[v].append(i)
        ins[w].append(i)
    all_arcs = set(range(len(arcs)))
    reachable = reach(arcs, all_arcs, 0)
    assert x in reachable
    for u in (-1, 1):
        possibilities = []
        for current, other in ((left, right), (right, left)):
            if current not in reachable:
                continue
            possibilities.append((signed_paths(arcs, [x, current], [-u, u]), -u))
            if other not in reachable:
                extra = signed_paths(arcs, [x, current], [u, -u])
                path = path_to(arcs, all_arcs, 1, other)
                assert not set(path) & set(extra)
                extra.update({i: -u for i in path})
                possibilities.append((extra, u))
        loads = set()
        for values, bare in possibilities:
            def signs(indices):
                return [values.get(i, 0) for i in indices]
            assert tuple(v % 3 for v in signs(outs[0])) in TRIANGLE
            assert sum(signs(outs[1])) % 3 == (u + bare) % 3
            assert sum(signs(ins[x])) % 3 == bare % 3
            for bank in sites:
                row = signs(outs[bank]) + [-v for v in signs(ins[bank])]
                assert tuple(v % 3 for v in row) in DIAMOND
            first, second = (sum(signs(ins[v])) for v in (left, right))
            assert (first + second - u) % 3 == 0
            loads.add(first % 3)
        assert len(loads) >= 2
        for wires in product((-1, 1), repeat=4):
            if (sum(wires) + u) % 3 == 0:
                assert any((sum(wires[:2]) + a) % 3 for a in loads)
    return sum(v not in reachable for v in (left, right))


if __name__ == '__main__':
    rng = Random(4375)
    n = isolated = 0
    for k in range(15):
        banks = list(range(2, k + 2))
        x, left, right = range(k + 2, k + 5)
        starts = [0, 0, 0, 1] + banks * 2
        ends = [x, x, left, right] + banks * 2
        orders = permutations(ends) if k < 2 else (rng.sample(ends, len(ends)) for _ in range(144))
        for order in orders:
            isolated += check(list(zip(starts, order)), k)
            n += 1
    assert 0 < isolated < n
    print(n, "networks with both bare-current signs and all balanced five-wire rows;", isolated, "isolated-spine cases")
