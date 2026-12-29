"""Finite check for two full twin classes in the eight-color problem.
Run with Python 3. No dependencies or input files.
"""
from collections import Counter
from itertools import permutations, product

C = tuple(range(8))
I = (0, 1)


def missing(word):
    return tuple(c for c in C if c not in word)


def groups(p, q):
    """Residual permutations grouped by each invariant triple."""
    data = {}
    rows = missing(p)
    for y in permutations(missing(q)):
        extra = frozenset(zip(rows, y))
        if any(r == c for r, c in extra):
            continue
        f = dict(zip(p, q))
        f.update(extra)
        for r in C:
            if r < f[r] and r < f[f[r]] and f[f[f[r]]] == r:
                T = frozenset((r, f[r], f[f[r]]))
                data.setdefault(T, []).append(extra)
    return data


def supports(perms):
    """All nonempty unions of residual permutations."""
    family = {frozenset()}
    for perm in perms:
        family |= {A | perm for A in family}
    family.remove(frozenset())
    return family


def candidates(L, words):
    """A profile is (word, triple for row 0, triple for row 1)."""
    options = {}
    for a in words:
        maps = [groups(row, a) for row in L]
        for s, t in product(*maps):
            P, Q = maps[0][s], maps[1][t]
            cells = (set().union(*P), set().union(*Q))
            offers = {}
            for b in words:
                colors = {c for c in missing(a+b)
                          if all((b[i], c) in cells[i] for i in I)}
                if colors:
                    offers[b] = colors
            if a in offers:
                options[a, s, t] = (offers, (P, Q))
    return options


def prune(A, options):
    """Keep possible colors from each profile to each required word."""
    D = {p: {b: offers[b] for b in A}
         for p, (offers, _) in options.items() if p[0] in A and A <= offers.keys()}
    while A == {p[0] for p in D}:
        reverse = {(a, b): set() for a, b in product(A, repeat=2)}
        for p, offers in D.items():
            for b, colors in offers.items():
                reverse[b, p[0]].update(colors)
        reduced = {}
        for p, offers in D.items():
            colors = {b: offers[b] & reverse[p[0], b] for b in A}
            if not all(colors.values()):
                continue
            ok = []
            for i, perms in enumerate(options[p][1]):
                cells = {(b[i], c) for b in A for c in colors[b]}
                ok.append(set().union(*(perm for perm in perms if perm <= cells)))
            for b in A:
                colors[b] = {c for c in colors[b] if all((b[i], c) in ok[i] for i in I)}
            if all(colors.values()):
                reduced[p] = colors
        if D == reduced:
            return D
        D = reduced
    return {}


def compatible(D, p, q):
    return bool(D[p][q[0]] & D[q][p[0]])


def selections(D, choices, chosen=()):
    """All mutually compatible selections of one profile per word."""
    if not choices:
        yield chosen
        return
    a = min(choices, key=lambda x: len(choices[x]))
    for p in choices[a]:
        rest = {b: [q for q in choices[b] if compatible(D, p, q)]
                for b in choices if b != a}
        if all(rest.values()):
            yield from selections(D, rest, chosen + (p,))


def check(L, T, expected):
    perms = groups(*L)[frozenset(T)]
    family = supports(perms)
    words = set().union(*perms)
    options = candidates(L, words)
    # Each positive profile must offer at least one color to every word
    # in the actual support, including its own word.
    domains = {a: [set(offers) for p, (offers, _) in options.items() if p[0] == a]
               for a in words}
    stats = Counter()
    print("Core", L, "triple", T, "permutations", len(perms), "supports", len(family))
    for A in family:
        if not all(any(A <= domain for domain in domains[a]) for a in A):
            continue
        stats['covered'] += 1
        D = prune(A, options)
        if not D:
            continue
        stats['stable'] += 1
        choices = {a: [p for p in D if p[0] == a] for a in A}
        for K in selections(D, choices):
            stats['selections'] += 1
            # Any additional positive profile must be compatible with all of K.
            U = {p for p in D if all(compatible(D, p, q) for q in K)}
            if U != set(K):
                raise RuntimeError(("unexcluded extra profiles", A, K, U))
            # Thus each selected profile has to see all six missing colors in K.
            for p in K:
                seen = set().union(*(D[p][q[0]] & D[q][p[0]] for q in K))
                if len(seen) != 5:
                    raise RuntimeError(("unexpected color count", A, K, p, seen))
                stats['five colors'] += 1
    counts = tuple(stats[s] for s in ('covered', 'stable', 'selections', 'five colors'))
    if (len(perms), len(family), *counts) != expected:
        raise RuntimeError(("unexpected totals", L, T, len(perms), len(family), counts))
    print("  covered, stable, selections, profiles seeing five colors:",
          *counts)


if __name__ == "__main__":
    check(((0, 1), (1, 0)), (2, 3, 4), (4, 9, 9, 4, 12, 72))
    check(((0, 1), (1, 2)), (0, 1, 2), (44, 64515, 12510, 24, 0, 0))
    check(((0, 1), (1, 2)), (5, 6, 7), (6, 21, 19, 0, 0, 0))
