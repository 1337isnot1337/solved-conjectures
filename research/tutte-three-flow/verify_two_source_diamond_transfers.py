"""Check integral routing, signs and actual finite-field bank currents."""

from collections import defaultdict, deque
from itertools import permutations, product
from random import Random


def boundary_rows(edges, order):
    realizable = set()
    for currents in product((-1, 1), repeat=len(edges)):
        row = [0] * order
        for (u, v), current in zip(edges, currents):
            row[u] += current
            row[v] -= current
        realizable.add(tuple(x % 3 for x in row))
    return realizable


TRIANGLE = boundary_rows([(0, 1), (1, 2), (2, 0)], 3)
DIAMOND = boundary_rows([(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 4)


def route(arcs, sources, sinks):
    augmented = arcs + [(-1, v) for v in sources for _ in range(2)] + [(v, -2) for v in sinks]
    residual = defaultdict(list)
    for index, (v, w) in enumerate(augmented):
        residual[v].append((w, index, False))
        residual[w].append((v, index, True))
    used = set()
    for _ in sinks:
        incoming = {-1: None}
        queue = deque([-1])
        while queue and -2 not in incoming:
            vertex = queue.popleft()
            for w, edge, reverse in residual[vertex]:
                if w not in incoming and (edge in used) == reverse:
                    incoming[w] = vertex, edge
                    queue.append(w)
        assert -2 in incoming
        current = -2
        while current != -1:
            current, index = incoming[current]
            used.symmetric_difference_update({index})
    return {i for i in used if i < len(arcs)}


def realize(arcs, sources, sinks, banks, used, pairs):
    entering = defaultdict(list)
    leaving = defaultdict(list)
    for i, (v, w) in enumerate(arcs):
        leaving[v].append(i)
        entering[w].append(i)
    equations = defaultdict(list)

    def relate(pair, relative_sign):
        a, b = pair
        equations[a].append((b, relative_sign))
        equations[b].append((a, relative_sign))

    for source in sources:
        relate([i for i in leaving[source] if i in used], -1)
    for bank in banks:
        ins = [i for i in entering[bank] if i in used]
        outs = [i for i in leaving[bank] if i in used]
        assert len(ins) == len(outs)
        if len(ins) == 1:
            relate(ins + outs, 1)
        elif len(ins) == 2:
            relate(ins, -1)
            relate(outs, -1)
    for ends in pairs:
        relate([i for v in ends for i in entering[v] if i in used], -1)

    values = {}
    for initial in used:
        if initial in values:
            continue
        values[initial] = 1
        todo = [initial]
        while todo:
            edge = todo.pop()
            for other, relative in equations[edge]:
                sign = values[edge] * relative
                if other not in values:
                    values[other] = sign
                    todo.append(other)
                assert values[other] == sign
    for source in sources:
        assert tuple(values.get(i, 0) % 3 for i in leaving[source]) in TRIANGLE
    for bank in banks:
        row = [values.get(i, 0) for i in leaving[bank]] + [-values.get(i, 0) for i in entering[bank]]
        assert tuple(v % 3 for v in row) in DIAMOND
    spine_signs = [sum(values.get(i, 0) for i in entering[v]) for v in sinks[-2:]]
    if pairs[-1] == tuple(sinks[-2:]):
        assert spine_signs[0] == -spine_signs[1] and spine_signs[0] != 0
        for sign in (-1, 1):
            row = [sign, -sign, *spine_signs]
            assert tuple(v % 3 for v in row) in DIAMOND
        # Four individual cut-wire currents, two at each retained spine.
        for wires in product((-1, 1), repeat=4):
            if sum(wires) % 3:
                continue
            for reversal in (-1, 1):
                current = (sum(wires[:2]) + reversal * spine_signs[0]) % 3
                if current:
                    assert (current + sum(wires[2:]) + reversal * spine_signs[1]) % 3 == 0
                    break
            else:
                raise AssertionError((wires, spine_signs))


def check(banks_count, sink_orders):
    sources = [0, 1]
    banks = list(range(2, banks_count + 2))
    sinks = list(range(banks_count + 2, banks_count + 6))
    starts = sources * 3 + banks * 2
    ends = banks * 2 + [sinks[0], sinks[0], sinks[1], sinks[1], sinks[2], sinks[3]]
    count = 0
    for order in sink_orders(len(ends)):
        arcs = list(zip(starts, [ends[i] for i in order]))
        used = route(arcs, sources, sinks)
        for i in (1, 2, 3):
            pairs = [(sinks[0], sinks[i]), tuple(v for v in sinks if v not in (sinks[0], sinks[i]))]
            realize(arcs, sources, sinks, banks, used, pairs)
            count += 1
    return count


if __name__ == "__main__":
    rng = Random(375)
    tests = check(0, lambda n: permutations(range(n)))
    for k in range(1, 15):
        tests += check(k, lambda n: (rng.sample(range(n), n) for _ in range(96)))
    print(tests, "two-source network and terminal pairing checks with physical bank currents")
