#!/usr/bin/env python3
"""Exact optimal edge-path partition size and count on a supplied nice tree.

Nodes are ("leaf",), ("vertex", child, v), ("edge", child, u, v),
("forget", child, v), or ("join", left, right). Leaves and root bags
must be empty; each edge must be introduced exactly once. The caller
must supply a valid decomposition. Paths are unlabeled and unoriented.
"""
from collections import Counter
from functools import cache
from itertools import combinations
from math import factorial, prod
from random import Random


def put(table, live, closed, ways):
    old = table.get(live)
    if old is None or closed < old[0]:
        table[live] = closed, ways
    elif old[0] == closed:
        table[live] = closed, old[1] + ways


@cache
def combine(left, right):
    """A signature is a sorted tuple of nonempty boundary components."""
    components = left + right
    parent = list(range(len(components)))
    loc, degree = {}, {}

    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i

    for i, component in enumerate(components):
        for v, d in component:
            degree[v] = degree.get(v, 0) + d
            if degree[v] > 2:
                return None
            if v in loc:
                a, b = root(i), root(loc[v])
                if a == b:
                    return None
                parent[a] = b
            else:
                loc[v] = i
    merged = {}
    for v, d in sorted(degree.items()):
        merged.setdefault(root(loc[v]), []).append((v, d))
    return tuple(sorted(tuple(c) for c in merged.values()))


def set_count(counts, key, delta):
    counts[key] += delta
    if not counts[key]:
        del counts[key]


def join_tables(left, right):
    table = {}
    for aa, (ca, wa) in left.items():
        for bb, (cb, wb) in right.items():
            a, b = dict(aa), dict(bb)
            total = prod(factorial(x) for x in (*a.values(), *b.values()))
            pairs = [(s, t, r) for s in a for t in b
                     if (r := combine(s, t)) is not None]
            merged = Counter()

            def visit(i, denominator):
                if i == len(pairs):
                    unpaired = (*a.values(), *b.values())
                    denom = denominator * prod(factorial(x) for x in unpaired)
                    live = Counter(a) + Counter(b) + merged
                    put(table, tuple(sorted(live.items())),
                        ca + cb, wa * wb * (total // denom))
                    return
                s, t, r = pairs[i]
                for x in range(min(a[s], b[t]) + 1):
                    a[s] -= x
                    b[t] -= x
                    set_count(merged, r, x)
                    visit(i + 1, denominator * factorial(x))
                    set_count(merged, r, -x)
                    a[s] += x
                    b[t] += x

            visit(0, 1)
    return table


def solve(root):
    """Return (minimum number of paths, number attaining it)."""
    def visit(node):
        op, *args = node
        if op == "leaf":
            return {(): (0, 1)}
        if op == "join":
            return join_tables(visit(args[0]), visit(args[1]))
        table = {}
        child = visit(args[0])
        if op == "vertex":
            return child  # Zero boundary degrees are implicit.
        for summed, (cost, ways) in child.items():
            counts = Counter(dict(summed))
            if op == "edge":
                u, v = args[1:]
                edge = (tuple(sorted(((u, 1), (v, 1)))),)
                set_count(counts, edge, 1)
                put(table, tuple(sorted(counts.items())), cost, ways)
                set_count(counts, edge, -1)
                for sig, multiplicity in summed:
                    dest = combine(sig, edge)
                    if dest is not None:
                        set_count(counts, sig, -1)
                        set_count(counts, dest, 1)
                        put(table, tuple(sorted(counts.items())),
                            cost, ways * multiplicity)
                        set_count(counts, dest, -1)
                        set_count(counts, sig, 1)
            elif op == "forget":
                v = args[1]
                dest_counts = Counter()
                extra = 0
                for sig, multiplicity in summed:
                    dest = tuple(tuple(item for item in c if item[0] != v)
                                 for c in sig)
                    if () in dest:
                        if len(dest) != 1:
                            break
                        extra += multiplicity
                    else:
                        dest_counts[tuple(sorted(dest))] += multiplicity
                else:
                    put(table, tuple(sorted(dest_counts.items())),
                        cost + extra, ways)
            else:
                raise ValueError(op)
        return table
    return visit(root)[()]


def direct(edges):
    """Enumerate every simple path edge set, then exact covers."""
    adjacent = {}
    for i, (u, v) in enumerate(edges):
        adjacent.setdefault(u, []).append((v, i))
        adjacent.setdefault(v, []).append((u, i))
    paths = set()

    def walk(v, seen, mask):
        if mask:
            paths.add(mask)
        for u, i in adjacent[v]:
            if u not in seen:
                walk(u, seen | {u}, mask | (1 << i))

    for v in adjacent:
        walk(v, {v}, 0)
    anchored = tuple(tuple(p for p in paths if p & (1 << i))
                     for i in range(len(edges)))

    @cache
    def cover(rest):
        if not rest:
            return 0, 1
        best, count = len(edges) + 1, 0
        for p in anchored[(rest & -rest).bit_length() - 1]:
            if p & rest == p:
                cost, ways = cover(rest ^ p)
                cost += 1
                if cost < best:
                    best, count = cost, ways
                elif cost == best:
                    count += ways
        return best, count

    return cover((1 << len(edges)) - 1)


def piece(bag, private, edges):
    node = ("leaf",)
    for v in (*bag, *private):
        node = ("vertex", node, v)
    for u, v in edges:
        node = ("edge", node, u, v)
    for v in private:
        node = ("forget", node, v)
    return node


def forget(node, bag):
    for v in bag:
        node = ("forget", node, v)
    return node


def main():
    rng = Random(583)
    checked = 0
    for n in range(5):
        vertices = tuple(range(n))
        pairs = list(combinations(vertices, 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if (mask >> i) & 1]
            assert solve(forget(piece(vertices, (), edges), vertices)) == direct(edges), edges
            checked += 1
    full_bag = checked
    for k in range(1, 5):
        bag = tuple(range(k))
        shared = list(combinations(bag, 2))
        accepted = 0
        while accepted < 64:
            parts = (tuple(range(k, k + 2)), tuple(range(k + 2, k + 4)),
                     tuple(range(k + 4, k + 5)))
            pieces, edges = [], []
            ownership = {e: rng.randrange(5) for e in shared}
            for i, part in enumerate(parts):
                local = [e for e in combinations(bag + part, 2)
                         if ((e in ownership and ownership[e] == i) or
                             (e not in ownership and rng.random() < 0.34))]
                edges.extend(local)
                pieces.append(piece(bag, part, local))
            if len(edges) > 9:
                continue
            accepted += 1
            node = ("join", ("join", pieces[0], pieces[1]), pieces[2])
            assert solve(forget(node, bag)) == direct(edges), (bag, edges)
            checked += 1
    # A star has an explicit pairing count, including degrees beyond the
    # small tests. Each pair of spokes forms one path; at most one is loose.
    for n in range(1, 50):
        spokes = [piece((0,), (i,), [(0, i)]) for i in range(1, n + 1)]
        node = spokes.pop()
        while spokes:
            node = ("join", node, spokes.pop())
        assert solve(("forget", node, 0)) == (
            (n + 1) // 2, factorial(n) // (2 ** (n // 2) * factorial(n // 2)))
    print(f"{full_bag} exhaustive labeled graphs, {checked-full_bag} nested separator fixtures,"
          " and 49 exact star counts passed")


if __name__ == "__main__":
    main()
