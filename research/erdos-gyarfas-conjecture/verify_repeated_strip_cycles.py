#!/usr/bin/env python3
"""Direct physical replay for the repeated two-permutation strip theorem."""
from itertools import permutations, product
from math import lcm
from random import Random


def orbit_sizes(a, d):
    p = 1
    for x in range(len(a)):
        k, y = 1, a[x]
        while y != x:
            k, y = k + 1, a[y]
        p = lcm(p, k)
    adj = [set() for _ in a]
    for x in range(len(a)):
        u, v = x, d[x]
        for _ in range(p):
            adj[u].add(v)
            adj[v].add(u)
            u, v = a[u], a[v]
    unseen, parts = set(range(len(a))), []
    while unseen:
        part = {min(unseen)}
        while True:
            nxt = part.union(*(adj[x] for x in part))
            if nxt == part:
                break
            part = nxt
        unseen -= part
        parts.append(len(part))
    return parts


def physical_cycle(a, d, n):
    w = len(a)
    b = tuple(a[d[x]] for x in range(w))
    y, x = 0, d[0]
    if d[x] == y:
        return [(0, 0, y), (1, 1, a[x]), (0, 0, x), (1, 1, a[y])]
    states = {(a[y], b[x]): None}
    layers = [states]
    for _ in range(1, n):
        step = {}
        for u, v in states:
            for s, t in product((a[u], b[u]), (a[v], b[v])):
                if s != t:
                    step.setdefault((s, t), (u, v))
        states = step
        layers.append(states)
    target = next(((u, v) for u, v in states if d[u] == v or d[v] == u), None)
    if target is None:
        return None
    u, v = target
    fork = a[v] if d[u] == v else a[u]
    spine = [target]
    for layer in reversed(layers[1:]):
        spine.append(layer[spine[-1]])
    path = [(0, 0, y)], [(0, 0, x)]
    for level, (u, v) in enumerate(reversed(spine), 1):
        for idx, z in enumerate((u, v)):
            path[idx].extend(((level, 1, z), (level, 0, z)))
    return path[0] + [(n + 1, 1, fork)] + path[1][::-1] + [(1, 1, a[x])]


def audit(a, d, n, witness):
    assert len(witness) == len(set(witness))
    if len(witness) == 4:
        assert d[d[0]] == 0
    else:
        assert len(witness) == 4 * n + 4
        assert min(i for i, _, _ in witness) == 0
        assert max(i for i, _, _ in witness) == n + 1
    for v, u in zip(witness, witness[1:] + witness[:1]):
        if v[1] == 1:
            v, u = u, v
        i, side, x = v
        j, other_side, y = u
        assert (side, other_side) == (0, 1)
        assert (j == i and x == y) or (j == i + 1 and y in (a[x], a[d[x]]))


def height(w):
    return 1 if w <= 2 else 1 << (w * (w - 1) // 2 * height(w // 2) + 1).bit_length()


def variable_witness(ds, labels, first, ledger):
    h, w = height(len(labels)), len(labels)
    assert len(ds) >= first + h
    last = first + h - 1
    for i in range(first, last + 1):
        d = ds[i]
        for y in labels:
            x = d[y]
            if d[x] == y:
                ledger["square"] += 1
                return [(i, 0, y), (i + 1, 1, x), (i, 0, x), (i + 1, 1, y)]
    m, capacity = height(w // 2), w * (w - 1) // 2
    for left in range(first + 1, first + 1 + m * capacity, m):
        groups = {x: x for x in labels}
        for d in ds[left:left + m]:
            for x in labels:
                source, target = groups[x], groups[d[x]]
                if source != target:
                    for y in labels:
                        if groups[y] == source:
                            groups[y] = target
        if len(set(groups.values())) > 1:
            small = min(({x for x in labels if groups[x] == g}
                         for g in set(groups.values())), key=len)
            assert 2 <= len(small) <= w // 2
            ledger["restrict"] += 1
            return variable_witness(ds, sorted(small), left, ledger)
    y = min(labels)
    x = ds[first][y]
    states = {(y, ds[first][x]): None}
    layers = [states]
    for d in ds[first + 1:last]:
        step = {}
        for u, v in states:
            for s, t in product((u, d[u]), (v, d[v])):
                if s != t:
                    step.setdefault((s, t), (u, v))
        states = step
        layers.append(states)
    assert len({frozenset(q) for q in states}) == capacity
    d = ds[last]
    target = next((q for q in states if d[q[0]] == q[1] or d[q[1]] == q[0]))
    u, v = target
    fork = v if d[u] == v else u
    spine = [target]
    for layer in reversed(layers[1:]):
        spine.append(layer[spine[-1]])
    path = [(first, 0, y)], [(first, 0, x)]
    for level, (u, v) in enumerate(reversed(spine), first + 1):
        for idx, z in enumerate((u, v)):
            path[idx].extend(((level, 1, z), (level, 0, z)))
    witness = path[0] + [(last + 1, 1, fork)] + path[1][::-1] + [(first + 1, 1, x)]
    assert len(witness) == 4 * h
    ledger["full"] += 1
    return witness


def variable_audit():
    rng = Random(240021)
    ledger = dict(square=0, restrict=0, full=0)
    count = 0
    for w in range(2, 11):
        for trial in range(12):
            h = height(w)
            ds, relabel = [], []
            for level in range(h + 1):
                row = list(range(w))
                rng.shuffle(row)
                relabel.append(row)
                if level == h:
                    break
                if trial == 0 and w >= 6:
                    blocks = [list(range(w // 2)), list(range(w // 2, w))]
                elif trial == 1:
                    blocks = [[0, 1], list(range(2, w))] if w >= 4 else [list(range(w))]
                else:
                    blocks = [list(range(w))]
                d = list(range(w))
                for block in blocks:
                    rng.shuffle(block)
                    for x, y in zip(block, block[1:] + block[:1]):
                        d[x] = y
                assert all(d[x] != x for x in range(w))
                ds.append(d)
            witness = variable_witness(ds, list(range(w)), 0, ledger)
            assert len(witness) <= 4 * h and len(witness) & (len(witness) - 1) == 0
            # Conjugate out of normalized coordinates, and audit edges in
            # the original independently tabulated A_i, B_i permutations.
            physical = [(i, side, relabel[i][x]) for i, side, x in witness]
            assert len(physical) == len(set(physical))
            a, b = {}, {}
            for i in range(h):
                for x in range(w):
                    u = relabel[i][x]
                    a[i, u] = relabel[i+1][x]
                    b[i, u] = relabel[i+1][ds[i][x]]
            for x, y in zip(physical, physical[1:] + physical[:1]):
                if x[1] == 1:
                    x, y = y, x
                i, side, u = x
                j, other, v = y
                assert (side, other) == (0, 1)
                assert (i == j and u == v) or (j == i+1 and v in (a[i, u], b[i, u]))
            count += 1
    assert all(ledger.values())
    print(f"{count} variable strips; certificate branches {ledger}")


def main():
    examples = []
    for w in range(2, 6):
        ps = list(permutations(range(w)))
        ds = [d for d in ps if all(x != d[x] for x in range(w))]
        examples.extend((a, d) for a in ps for d in ds)
    rng = Random(642109)
    for w in range(6, 13):
        for _ in range(60):
            a, d = list(range(w)), list(range(w))
            rng.shuffle(a)
            while any(x == d[x] for x in range(w)):
                rng.shuffle(d)
            examples.append((tuple(a), tuple(d)))
    examples.append(((3, 4, 5, 0, 1, 2), (1, 2, 0, 4, 5, 3)))
    count, many, forks, dyadic, extras = len(examples), 0, 0, 0, 0
    for a, d in examples:
        many += len(orbit_sizes(a, d)) > 1
        for n in (3, 7, 15, 31, 63):
            witness = physical_cycle(a, d, n)
            if witness is not None:
                audit(a, d, n, witness)
                assert len(witness) & (len(witness) - 1) == 0
                dyadic += 1
                forks += len(witness) > 4
            else:
                assert n < 63
        for n in (32, 33, 34):
            witness = physical_cycle(a, d, n)
            assert witness is not None
            audit(a, d, n, witness)
            extras += len(witness) > 4
    print(f"{count} templates ({many} multi-orbit), {dyadic} dyadic witnesses "
          f"({forks} two-fork), {extras} additional exact-length two-fork witnesses")


if __name__ == "__main__":
    main()
    variable_audit()
