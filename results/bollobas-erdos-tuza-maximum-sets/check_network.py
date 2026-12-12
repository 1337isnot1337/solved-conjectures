"""Finite diagnostics for routing.md, Python 3.12, standard library."""
from itertools import combinations, permutations, product
from math import comb


def tiny_graph(drop=""):
    """Two senders, two input/output relays, no intermediate columns.

    One test suffices for direct addressing. A combined port/message
    slot replaces the separate bit slots. A relay has a (message, cut)
    slot and a padding slot, with one positive unit between them.
    """
    keys = tuple(range(6))
    # Targets 0 and 1 are data. The others are the two units at each relay.
    slots = []
    label = []
    adj = []

    def vertex(key):
        i = len(label)
        label.append(key)
        adj.append(0)
        return i

    def join(i, j):
        assert i != j
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def slot(name, values):
        items = {v: vertex((name, v)) for v in values}
        for a, b in combinations(items.values(), 2):
            join(a, b)
        slots.append(sum(1 << i for i in items.values()))
        return items

    data = [slot(("data", j), [0])[0] for j in range(2)]
    relays = []
    for j in range(2):
        zero, pos = (slot(("unit", j, x), [0])[0] for x in range(2))
        # Cut is the first key admitted on the right, so it may be 0.
        signs = [(x, c) for x in keys for c in range(7) if (x >= c) == bool(j)]
        msg = slot(("relay", j), signs)
        pad = slot(("pad", j), [0])[0]
        for v in (*msg.values(), pad):
            join(zero, v)
            join(pos, v)
        relays.append((zero, pos, msg, pad))

    for (_, c), v in relays[0][2].items():
        for (_, d), w in relays[1][2].items():
            if c != d and drop != "cut":
                join(v, w)

    ports = []
    for a in range(2):
        ordinary = slot(("ordinary", a), [0])[0]
        tests = slot(("test", a), keys)
        port = slot(("port", a), product(keys, range(2)))
        for v in (*tests.values(), *port.values()):
            join(ordinary, v)
        for (x, j), v in port.items():
            for y, w in tests.items():
                if x != y:
                    join(v, w)
            zero, _, msg, _ = relays[j]
            if drop != "trigger":
                join(v, zero)
            for (y, _), w in msg.items():
                if x != y:
                    join(v, w)
            if drop != "unique":
                for (_, z), w in ports:
                    if z == j:
                        join(v, w)
        ports.extend(port.items())

    for v, (name, x) in enumerate(label):
        if name[0] != "test":
            continue
        if x < 2:
            join(v, data[x])
            continue
        j, u = divmod(x - 2, 2)
        zero, pos, msg, pad = relays[j]
        join(v, pos if u else zero)
        for w in msg.values():
            join(v, w)
        if u:
            join(v, pad)
        elif drop != "port-mark":
            for (_, z), w in ports:
                if z == j:
                    join(v, w)
    assert all((a >> i) & 1 == 0 for i, a in enumerate(adj))
    return adj, slots


def optimum(adj, slots):
    """Enumerate all possibly optimal sets, branching by clique slot."""
    best = count = 0
    intersection = 0

    def search(live, known):
        nonlocal best, count, intersection
        size = known.bit_count()
        if not live:
            if size > best:
                best, count, intersection = size, 1, known
            elif size == best:
                count += 1
                intersection &= known
            return
        parts = [s & live for s in slots if s & live]
        if size + len(parts) < best:
            return
        part = max(parts, key=int.bit_count)
        rest = live ^ part
        while part:
            v = part & -part
            part ^= v
            search(rest & ~adj[v.bit_length() - 1], known | v)
        search(rest, known)

    search((1 << len(adj)) - 1, 0)
    return best, count, intersection


def local_payments():
    cases = 0
    for b in range(2, 14):
        for missing in range(1 << b):
            s = missing.bit_count()
            excluded = missing | (missing >> 1)
            available = b - excluded.bit_count()
            assert available <= b - s
            if not missing & 1:
                # Active but incomplete. Trigger also forbids ordinary 0.
                assert min(b - 1, available) <= b - s - 1
            edges = missing | (missing << 1)
            assert b + 1 - edges.bit_count() <= b - s + int(not missing)
            cases += 1
    return cases


def addresses(x, z, y, t):
    path = [x]
    for target in (z, y):
        for i in range(t):
            path.append(path[-1] ^ ((path[-1] ^ target) & (1 << i)))
    return path


def routes():
    """Every deletion of up to two positions and every allowed matching."""
    size = 4
    t = 2
    a = range(size)
    paths = {(x, z, y): tuple((i, w) for i, w in enumerate(addresses(x, z, y, t)))
             for x, z, y in product(a, repeat=3)}
    cases = matchings = 0
    positions = list(product(range(2 * t + 1), a))
    for ndel in range(3):
        for blocked in combinations(positions, ndel):
            bad = frozenset(blocked)
            left = [sum(not bad.isdisjoint(paths[x, z, 0][:t+1]) for z in a) for x in a]
            right = [sum(not bad.isdisjoint(paths[0, z, y][t:]) for z in a) for y in a]
            assert max(sum(left), sum(right)) <= ndel * size
            ins = [x for x in a if left[x] <= size // 4]
            outs = [y for y in a if right[y] <= size // 4]
            choices = {(x, y): [paths[x, z, y] for z in a if bad.isdisjoint(paths[x, z, y])]
                       for x, y in product(ins, outs)}
            assert all(len(v) >= size // 2 for v in choices.values())
            for k in range(min(len(ins), len(outs)) + 1):
                for sources in combinations(ins, k):
                    for dests in permutations(outs, k):
                        pairs = tuple(zip(sources, dests))
                        loads = {}
                        for pair in pairs:
                            for path in choices[pair]:
                                for w in path:
                                    # Multiply by 12, divisible by 2, 3 and 4.
                                    loads[w] = loads.get(w, 0) + 12 // len(choices[pair])
                        assert all(v <= 24 for v in loads.values())
                        # Even two copies per internal position suffice in this test.
                        def feasible(assignment):
                            return all(max(col.count(z) for z in col) <= 2
                                       for col in zip(*assignment))
                        assert any(feasible(j) for j in product(*(choices[p] for p in pairs)))
                        matchings += 1
            cases += 1
    assert cases == 1 + len(positions) + comb(len(positions), 2)
    return cases, matchings


def cuts():
    count = good = 0
    for seq in product(range(5), repeat=8):
        # 0 means unoccupied. Each node cut can be chosen independently.
        ok = True
        for k in (4, 2, 1):
            for i in range(0, 8, 2 * k):
                left = max(seq[i:i+k])
                right = min((v for v in seq[i+k:i+2*k] if v), default=5)
                if left >= right:
                    ok = False
                    break
            if not ok:
                break
        used = [v for v in seq if v]
        assert ok == (used == sorted(set(used)))
        count += 1
        good += ok
    assert good == sum(comb(4, i) * comb(8, i) for i in range(5))
    return count, good


if __name__ == "__main__":
    assert __debug__
    print("Unavailable unit masks", local_payments())
    print("Blocked position sets and matchings", *routes())
    print("Output strings and feasible strings", *cuts())
    for omit in ("", "port-mark", "unique", "cut", "trigger"):
        graph, partition = tiny_graph(omit)
        alpha, maxima, common = optimum(graph, partition)
        print(omit or "all rules", "vertices", len(graph), "alpha", alpha, "optima", maxima)
        if omit:
            assert alpha > 8
        else:
            assert alpha == 8
