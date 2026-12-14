#!/usr/bin/env python3
"""Finite checks for the phase, cutting and split–merge identities. Python 3.12."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod


def compose(f, g):
    return tuple(f[x] for x in g)


def inv(p):
    return tuple(p.index(i) for i in range(len(p)))


def switch(n, x, y):
    a = list(range(n))
    a[x], a[y] = y, x
    return tuple(a)


def phases(w, generators):
    prefix = [tuple(range(len(generators[0])))]
    for a in w:
        prefix.append(compose(generators[a], prefix[-1]))
    return prefix


def cycles(p):
    unseen = set(range(len(p)))
    out = []
    while unseen:
        q = [min(unseen)]
        while p[q[-1]] != q[0]:
            q.append(p[q[-1]])
        unseen.difference_update(q)
        out.append(q)
    return out


def lengths(p):
    return tuple(sorted(map(len, cycles(p)), reverse=True))


def primitive(w):
    return all(w != w[i:] + w[:i] for i in range(1, len(w)))


def reconstruct(p, marks):
    # Right composition by swaps of successive pairs of distinct marked labels.
    gap, successor, uncut = {}, {}, []
    for c in cycles(p):
        marked = [x for x in c if x in marks]
        if not marked:
            uncut.append(len(c))
            continue
        for i, x in enumerate(marked):
            y = marked[(i+1) % len(marked)]
            gap[x] = (c.index(y) - c.index(x)) % len(c) or len(c)
            successor[x] = y
    edges = tuple(marks.index(successor[marks[i ^ 1]]) for i in range(len(marks)))
    merged = [sum(gap[marks[i ^ 1]] for i in cycle) for cycle in cycles(edges)]
    return tuple(sorted(uncut + merged, reverse=True))


def cuts():
    trials = distinct = collisions = 0
    for n in range(1, 5):
        perms = list(permutations(range(n)))
        words = [(0,), (0, 1), (0, 0, 1, 1), (0, 1)*2, (0, 1, 0, 0, 1, 1),
                 (0, 0, 1, 0, 1, 1, 0, 1)]
        for w in words:
            for a in set(w):
                drift = 0
                for g in product(perms, repeat=2):
                    prefix = phases(w, g)
                    old = prefix[-1]
                    back = [inv(prefix[i]) for i in range(len(w)) if w[i] == a]
                    for x, y in product(range(n), repeat=2):
                        h = list(g)
                        h[a] = compose(g[a], switch(n, x, y))
                        actual = phases(w, h)[-1]
                        predicted = old
                        marks = []
                        for b in reversed(back):
                            u, v = b[x], b[y]
                            predicted = compose(predicted, switch(n, u, v))
                            marks.extend([u, v])
                        assert predicted == actual
                        if len(set(marks)) == len(marks):
                            assert reconstruct(old, marks) == lengths(actual)
                            distinct += 1
                        else:
                            collisions += 1
                        change = len(cycles(actual)) - len(cycles(old))
                        assert abs(change) <= len(back)
                        drift += change
                        trials += 1
                assert drift == 0
    # Simultaneous cuts with up to four pairs, including splits and re-joins.
    paired = 0
    for p in [(1, 2, 3, 4, 5, 6, 7, 0), (1, 2, 0, 4, 3, 6, 7, 5)]:
        for marks in permutations(range(8)):
            if any(marks[i] > marks[i+1] for i in range(0, 8, 2)):
                continue
            q = p
            for i in range(0, 8, 2):
                q = compose(q, switch(8, marks[i], marks[i+1]))
            assert lengths(q) == reconstruct(p, list(marks))
            paired += 1
    return trials, distinct, collisions, paired


def profiles():
    # Binary joint color types on four vertices. Work with counts, no floating point.
    tests = equality = nonproduct = 0
    for ell in range(1, 6):
        for w in product(range(2), repeat=ell):
            # Check one representative up to color exchange and phase rotation.
            if w[0] or any(w > w[i:] + w[:i] for i in range(1, ell)):
                continue
            blocks = [[i for i in range(ell) if w[i] == a] for a in set(w)]
            partitions = [tuple(w[(j+k) % ell] for k in range(ell)) for j in range(ell)]
            assert (len(set(partitions)) == ell) == primitive(w)
            for rows in combinations_with_replacement(list(product(range(2), repeat=ell)), 4):
                def project(index, offset=0):
                    return Counter(tuple(row[(i+offset) % ell] for i in index) for row in rows)
                marg = [project(block) for block in blocks]
                if marg != [project(block, 1) for block in blocks]:
                    continue
                tests += 1
                joint = Counter(rows)
                def arrangements(counts):
                    return factorial(4) // prod(factorial(x) for x in counts.values())
                assert arrangements(joint) <= prod(map(arrangements, marg))
                if not all(count * 4**(len(blocks)-1) ==
                           prod(m[tuple(row[i] for i in b)] for m, b in zip(marg, blocks))
                           for row, count in joint.items()):
                    continue
                equality += 1
                one = project([0])
                iid = all(count * 4**(ell-1) == prod(one[(b,)] for b in row)
                          for row, count in joint.items())
                if not iid:
                    nonproduct += 1
                    assert not primitive(w)
    assert nonproduct > 0  # the periodic negative control must detect dependencies
    return tests, equality, nonproduct


def partitions(n, limit):
    if n == 0:
        yield ()
    for k in range(min(n, limit), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def discrete_kernel():
    checks = 0
    for n in range(1, 11):
        weights, arrivals = {}, Counter()
        for parts in partitions(n, n):
            denom = prod(k**c * factorial(c) for k, c in Counter(parts).items())
            weights[parts] = factorial(n) // denom
            p = []
            for length in parts:
                i = len(p)
                p.extend([*range(i+1, i+length), i])
            dist = Counter(lengths(compose(p, switch(n, a, b)))
                           for a, b in product(range(n), repeat=2))
            direct = Counter()
            for i, k in enumerate(parts):
                rest = list(parts)
                rest.pop(i)
                for d in range(k):
                    split = [d, k-d] if d else [k]
                    direct[tuple(sorted(rest + split, reverse=True))] += k
                for j, m in enumerate(rest):
                    merged = rest[:j] + rest[j+1:] + [k+m]
                    direct[tuple(sorted(merged, reverse=True))] += k*m
            assert direct == dist
            drift = sum(count * (len(q) - len(parts)) for q, count in dist.items())
            assert drift == 2 * sum(k*k for k in parts) - n*n - n
            for q, count in dist.items():
                arrivals[q] += weights[parts] * count
            checks += 1
        assert sum(weights.values()) == factorial(n)
        assert arrivals == {p: weight*n*n for p, weight in weights.items()}
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("switches, distinct, collisions, eight-mark reconstructions", cuts())
    print("balanced types, block products, periodic counterchecks", profiles())
    print("finite split-merge partitions, drifts and invariance", discrete_kernel())
