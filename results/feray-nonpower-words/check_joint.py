#!/usr/bin/env python3
"""Exact finite identities in JOINT-CYCLES.md. Python 3.12, standard library."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).with_name("check.py")))
compose, inv, switch, cycles = (base[k] for k in ("compose", "inv", "switch", "cycles"))


def circuits(k, limit):
    letters = tuple(range(1, k+1)) + tuple(range(-k, 0))
    for n in range(1, limit+1):
        for w in product(letters, repeat=n):
            if all(w[i-1] != -w[i] for i in range(n)):
                yield w


def oriented_strings(w, i):
    return (w[i:] + w[:i], tuple(-w[(i-1-j) % len(w)] for j in range(len(w))))


def refinement():
    # Retain rotations, inverses and powers as controls. Two phases are
    # equivalent precisely when they start the same unoriented periodic trace.
    words = list(circuits(2, 6)) + [w for w in circuits(3, 4) if any(abs(x) == 3 for x in w)]
    graph, target, primitive = {}, {}, set()
    for j, w in enumerate(words):
        n = len(w)
        for i in range(n):
            graph[j, i] = {w[i]: (j, (i+1) % n), -w[i-1]: (j, (i-1) % n)}
            assert len(graph[j, i]) == 2
            periodic = []
            for s in oriented_strings(w, i):
                k = next(k for k in range(1, n+1) if n % k == 0 and s[:k]*(n//k) == s)
                periodic.append(s[:k])
            assert periodic[0] != periodic[1]
            target[j, i] = min(periodic)
        if base["primitive"](w) and w == min(min(oriented_strings(w, i)) for i in range(n)):
            primitive.add(j)

    def classify(signatures):
        keys = {}
        return {p: keys.setdefault(v, len(keys)) for p, v in signatures.items()}

    for p, neighbors in graph.items():
        for a, q in neighbors.items():
            assert graph[q][-a] == p
    classes = classify({p: tuple(sorted(edges)) for p, edges in graph.items()})
    while True:
        new = classify({p: (classes[p], tuple(sorted((a, classes[q]) for a, q in edges.items())))
                        for p, edges in graph.items()})
        if new == classes:
            break
        classes = new
    assert classes == classify(target)
    selected = [c for p, c in classes.items() if p[0] in primitive]
    assert len(set(selected)) == len(selected)
    return len(words), len(graph), len(primitive), len(selected)


def prefixes(w, g):
    p = [tuple(range(len(g[0])))]
    for a in w:
        step = g[abs(a)-1]
        p.append(compose(step if a > 0 else inv(step), p[-1]))
    return p


def switches():
    tests = negative_wrap = wrong_end = twisted = 0
    n = 3
    labels = tuple(range(n))
    for w in circuits(2, 5):
        for g in product(tuple(permutations(labels)), repeat=2):
            p = prefixes(w, g)
            back = [inv(q) for q in p]
            if len(cycles(p[-1])) == 1:
                # One cycle of length three. Advancing through the wrap increments
                # its position modulo three. All edge identities must be exact.
                c = inv(tuple(cycles(p[-1])[0]))
                for i, a in enumerate(w):
                    src = (i + (a < 0)) % len(w)
                    dst = (i + (a > 0)) % len(w)
                    offset = (1 if a > 0 else -1) if i == len(w)-1 else 0
                    for x in labels:
                        y = g[abs(a)-1][x]
                        assert c[back[dst][y]] == (c[back[src][x]] + offset) % n
                        twisted += 1
            for a in set(map(abs, w)):
                qs = [i + (x < 0) for i, x in enumerate(w) if abs(x) == a]
                assert len(set(q % len(w) for q in qs)) == len(qs)
                for s, t in combinations_with_replacement(labels, 2):
                    changed = list(g)
                    changed[a-1] = compose(g[a-1], switch(n, s, t))
                    actual = prefixes(w, changed)[-1]
                    predicted = wrong = p[-1]
                    for q in reversed(qs):
                        predicted = compose(predicted, switch(n, back[q][s], back[q][t]))
                        r = q % len(w)
                        wrong = compose(wrong, switch(n, back[r][s], back[r][t]))
                    assert actual == predicted
                    if qs[-1] == len(w):
                        negative_wrap += 1
                        wrong_end += wrong != actual
                    tests += 1
    assert 0 < wrong_end < negative_wrap
    return tests, negative_wrap, wrong_end, twisted


def fibers():
    # Count the fibers of each of the three updates, including a component
    # consisting of a single part and nonprime moduli.
    tests = 0
    for m in range(2, 7):
        def uniform(hist, n, total, multiplicity):
            assert len(hist) == m**(n-1)
            assert all(len(x) == n and sum(x) % m == total and c == multiplicity
                       for x, c in hist.items())
            for r in range(n):
                projection = Counter()
                for x, c in hist.items():
                    projection[x[:r]+x[r+1:]] += c
                assert len(projection) == m**(n-1)
                assert set(projection.values()) == {multiplicity}

        for n in range(1, 5):
            for total in range(m):
                rows = [x for x in product(range(m), repeat=n) if sum(x) % m == total]
                split = Counter((b, (x[0]-b) % m) + x[1:] for x in rows for b in range(m))
                uniform(split, n+1, total, 1)
                tests += 1
                if n > 1:
                    merge = Counter(((x[0]+x[1]) % m,) + x[2:] for x in rows)
                    uniform(merge, n-1, total, m)
                    tests += 1
                for other in range(m):
                    for k in range(1, 4):
                        ys = [y for y in product(range(m), repeat=k) if sum(y) % m == other]
                        cross = Counter(((x[0]+y[0]) % m,) + x[1:] + y[1:]
                                        for x in rows for y in ys)
                        uniform(cross, n+k-1, (total+other) % m, 1)
                        tests += 1
    return tests


def marked_gaps():
    # Match endpoints in equal arcs, displaced by multiples of m. Include
    # marks on one cycle and on two cycles, with every order of the switches.
    tests = 0
    for m in (2, 3, 4):
        b = m+1
        for widths in [(6*b+1,), (2*b+1, 4*b+2)]:
            p, starts = [], []
            for width in widths:
                i = len(p)
                starts.extend(range(i, i+width-b+1, b))
                p.extend([*range(i+1, i+width), i])
            assert len(starts) == 6
            for chosen in combinations(starts, 4):
                for marks in permutations(chosen):
                    def cut(xs):
                        q = p
                        for i in (0, 2):
                            q = compose(q, switch(len(q), xs[i], xs[i+1]))
                        return sorted((len(row) % m, len(row)) for row in cycles(q))

                    before = cut(marks)
                    for shift in product((0, m), repeat=4):
                        after = cut([x + s for x, s in zip(marks, shift)])
                        assert [z for z, _ in before] == [z for z, _ in after]
                        assert sum(abs(x-y) for (_, x), (_, y) in zip(before, after)) <= 8*b
                        tests += 1
    return tests


def powers():
    tests = 0
    for length in range(1, 101):
        for d in range(1, 21):
            m = 3*d
            g = gcd(length % m, d)
            for sign in (-1, 1):
                out = tuple((i + sign*d) % length for i in range(length))
                assert list(map(len, cycles(out))) == [length//g]*g
                tests += 1
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("circuits, phases, root classes, distinct representative phases:", *refinement())
    print("switches, negative wraps, failed P0 substitutions, twisted identities:", *switches())
    print("residue fibers:", fibers())
    print("marked cuts:", marked_gaps())
    print("signed powers:", powers())
