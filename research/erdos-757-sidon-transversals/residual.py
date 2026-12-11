"""Check residual.md on subcubic records in Gilson's near-tight class list."""

import gzip
import re
import sys
from collections import Counter
from functools import cache
from itertools import combinations


def subsets(items):
    for size in range(len(items) + 1):
        for subset in combinations(items, size):
            yield frozenset(subset)


def components(edges):
    unseen = set(edges)
    while unseen:
        part = {unseen.pop()}
        todo = list(part)
        while todo:
            edge = todo.pop()
            neighbours = {f for f in unseen if f & edge}
            unseen -= neighbours
            todo.extend(neighbours)
            part |= neighbours
        yield part


def degrees(edges):
    return Counter(x for e in edges for x in e)


def perfect(edges):
    if not edges:
        yield []
        return
    e = next(iter(edges))
    for f in edges - {e}:
        if e & f:
            for tail in perfect(edges - {e, f}):
                yield [(e, f)] + tail


def check(n, H, tau, stats):
    @cache
    def defect(E):
        if not E:
            return 0
        e = next(iter(E))
        rest = E - {e}
        return min([1 + defect(rest)] + [defect(rest - {f}) for f in rest if e & f])

    @cache
    def cover(E):
        if not E:
            return 0
        return 1 + min(cover(frozenset(e for e in E if x not in e)) for x in next(iter(E)))

    assert cover(H) == tau
    m = len(H)
    best = -1
    remainders = []
    for I in subsets([x for x, v in degrees(H).items() if v == 3]):
        R = frozenset(e for e in H if not e & I)
        h = len(I)
        if m - len(R) != 3 * h or h - defect(R) != m - 2 * tau:
            continue
        if h > best:
            best, remainders = h, []
        if h == best:
            remainders.append(R)
    assert remainders
    flags = set()
    for R in remainders:
        stats['optima'] += 1
        D = {e for e in R if defect(R - {e}) == defect(R) - 1}
        A = {e for e in R - D if any(e & f for f in D)}
        C = R - D - A
        cubic = {x for x, v in degrees(R).items() if v == 3}
        assert not cubic.intersection(degrees(D))
        for x in cubic:
            assert cover(frozenset(e for e in R if x not in e)) == cover(R)
        terms = []
        for K in components(D):
            j = sum(v == 1 for v in degrees(K).values())
            assert j % 2 == len(K) % 2 == 1
            terms.append(9 - (len(K) + 3 * j) // 2)
        c, nc = len(C), len(degrees(C))
        base = 3 * (n - m) + 5 * len(A)
        assert 2 * (3 * n + m - 9 * tau) >= base + 3 * nc - 4 * c - sum(terms)
        if 2 * nc >= 3 * c and sum(max(0, t) for t in terms) <= base + c / 2:
            flags.add('sufficient')
        if 2 * nc < 3 * c:
            flags.add('dense')
        if cubic:
            flags.add('cubic')
        tested = False
        for M in perfect(C):
            tested = True
            stats['pairings'] += 1
            P = [e - (e & f) for pair in M for e, f in (pair, pair[::-1])]
            assert len(P) == c and all(len(e) == 2 for e in P)
            good = bad = 0
            for component in components(P):
                if len(component) % 2 == 0:
                    continue
                if any(v == 3 and all(len(part) % 2 == 0 for part in
                       components([e for e in component if x not in e]))
                       for x, v in degrees(component).items()):
                    good += 1
                else:
                    bad += 1
            if good or bad:
                flags.add('odd')
                assert not good or bad >= good + 2
            else:
                assert 2 * nc >= 3 * c
            for X in subsets(cubic):
                hits = [e & X for pair in M if all(f & X for f in pair) for e in pair]
                if hits:
                    flags.add('contacts')
                    singles = [e for e in hits if len(e) == 1]
                    assert 3 * len(X) - sum(map(len, hits)) >= 4 + len(singles) - len(set(singles))
        assert tested
    stats.update(flags)
    stats['systems'] += 1


if __name__ == '__main__':
    assert __debug__, 'run without -O'
    stats = Counter()
    with gzip.open(sys.argv[1], 'rt') as records:
        for line in records:
            if not line.startswith('CLASS'):
                continue
            n, m, tau = map(int, re.findall(r'\d+', line)[:3])
            H = frozenset(frozenset(map(int, code.split('.'))) for code in line.split()[-m:])
            if max(degrees(H).values()) <= 3:
                assert n == len(degrees(H)) and m == len(H)
                check(n, H, tau, stats)
    print(dict(sorted(stats.items())))
