"""Integer checks for the two-row second variation."""

import sys
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import excluded, forbidden, pair, triples

OLD = triples(2)
S = range(6)


def tight_links():
    banned = forbidden(2)
    for pairs in combinations(combinations(S, 2), 4):
        m = sum(pair(*p) for p in pairs)
        if all(m & b != b for b in banned):
            yield pairs


LINKS = list(tight_links())
A = [[sum(i in e and j in e for e in OLD) if i != j else 0 for i in S] for j in S]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def coordinates(link):
    g = [sum(i in e for e in link) for i in S]
    u = [9 - 4*g[i] - 2*g[(i+3) % 6] for i in S]
    assert sum(u) == 6 and all(dot(row, u) == 6*x for row, x in zip(A, g))
    return g, u


V = [coordinates(h) for h in LINKS]


def entry(i, j, count=0):
    n = dot(V[i][0], V[j][1])
    assert n % 2 == 0
    return n//2 - 3*count


def graph(types, completions=()):
    E = set(OLD)
    for i, t in enumerate(types, 6):
        E.update((*p, i) for p in LINKS[t])
    for (v, w), pages in zip(combinations(range(6, 6+len(types)), 2), completions):
        E.update((i, v, w) for i in pages)
    return E


def certify(edges):
    """Construct and verify rational weights. Only the last inequality certifies."""
    scale = 10**9
    x = [3*scale//8]*8
    for _ in range(1800):
        y = [0]*8
        for i, j, k in edges:
            z = x[i]*x[j]*x[k]
            y[i] += z
            y[j] += z
            y[k] += z
        total = sum(y)
        if total > 3*scale**2*1000417188:
            break
        x = [3*scale*t//total for t in y]
        x[0] += 3*scale - sum(x)
    assert min(x) >= 0 and sum(x) == 3*scale
    assert sum(x[i]*x[j]*x[k] for i, j, k in edges) > scale**2*1000417188


def pairs():
    assert len(LINKS) == 36
    diag = [entry(i, i) for i in range(36)]
    assert sorted(diag) == [0]*24 + [2]*12
    choices = {}
    certified = 0
    for i, j in combinations_with_replacement(range(36), 2):
        a, b = diag[i], diag[j]
        if a*b > 0:
            choices[i, j] = []
        for bits in range(64):
            pages = tuple(x for x in S if bits >> x & 1)
            r = entry(i, j, len(pages))
            if r >= (2 if a*b > 0 else 0):
                continue
            E = graph((i, j), [pages])
            if excluded(E, 8):
                continue
            if r*r > a*b and r < 0:
                certify(E)
                certified += 1
            else:
                assert i != j and a == b == 2 and r in (-2, -1, 1)
                choices[i, j].append((r, pages))
    print("Tight links:", len(diag), "with positive diagonal:", diag.count(2))
    print("Eight-vertex weight certificates:", certified)
    return [i for i, q in enumerate(diag) if q], choices


def check():
    types, choices = pairs()
    for n in (3, 4):
        tested = 0
        for group in combinations(types, n):
            for case in product(*(choices[p] for p in combinations(group, 2))):
                entries = [r for r, _ in case]
                if n == 3:
                    if min(entries) != -2 or sum(entries) >= -2:
                        continue
                elif entries.count(-1) < 5 or -2 in entries:
                    continue
                tested += 1
                E = graph(group, [w for _, w in case])
                assert excluded(E, 6+n)
        print("Forbidden joint assignments tested for", n, "outside vertices:", tested)


if __name__ == "__main__":
    check()
