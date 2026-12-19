"""Coloured, alternating circuits on the two twelve-point fibres."""
from itertools import permutations
from functools import cache

I = tuple(range(6))
WORDS = sorted(set(permutations((0, 0, 1, 1, 2, 2))))
NUM = {w: i for i, w in enumerate(WORDS)}
ALL = (1 << len(WORDS)) - 1
DIFFERENT = [[sum(1 << j for j, w in enumerate(WORDS) if w[i] != c)
           for c in range(3)] for i in I]


def bits(u):
    while u:
        p = u & -u
        yield p.bit_length() - 1
        u -= p


def cycles(n=6, limit=6):
    if not n:
        yield ()
    for d in range(1, min(limit, n) + 1):
        for q in cycles(n - d, d):
            yield tuple(range(1, d)) + (0,) + tuple(x + d for x in q)


def compose(a, b):
    return tuple(a[i] for i in b)


@cache
def transform(p):
    return tuple(NUM[compose(w, p)] for w in WORDS)


def normalizer(w):
    colors = list(dict.fromkeys(w))
    ren = tuple(colors.index(i) for i in range(3))
    return tuple(NUM[compose(ren, v)] for v in WORDS)


NORM = [normalizer(w) for w in WORDS]


def normalize(a, b, c, d):
    r = NORM[a]
    return r[a], r[b], r[c], r[d]


def middle(a, c):
    good = ALL
    for i in I:
        if a[i] == c[i]:
            good &= ALL ^ DIFFERENT[i][a[i]]
    return good


def candidates(pi):
    """List without repeats under the common three-colour renaming."""
    fixed = [i for i in I if pi[i] == i]
    for ai, a in enumerate(WORDS):
        if NORM[ai][ai] != ai:
            continue
        for ci, c in enumerate(WORDS):
            if any(a[i] == c[i] for i in fixed):
                continue
            allowed = middle(c, compose(a, pi))
            for bi in bits(middle(a, c)):
                b = WORDS[bi]
                ds = allowed
                for i, j in enumerate(pi):
                    if i == j or b[i] != c[i]:
                        ds &= DIFFERENT[i][b[i]]
                    if b[j] != a[j]:
                        ds &= DIFFERENT[i][b[j]]
                for di in bits(ds):
                    yield ai, bi, ci, di


def actions(pi):
    """Read each circuit forward, or backward when interchanging signs."""
    inverse = tuple(pi.index(i) for i in I)
    for m in permutations(I):
        if compose(m, pi) == compose(pi, m):
            t, u = transform(m), transform(compose(m, pi))
            yield (0, 1, 2, 3), (t, t, t, t)
            yield (2, 3, 0, 1), (t, t, u, u)
        if compose(m, pi) == compose(inverse, m):
            t, u = transform(m), transform(compose(m, pi))
            yield (1, 0, 3, 2), (t, t, u, u)
            yield (3, 2, 1, 0), (t, t, t, t)


def images(w, group):
    for (i, j, k, l), (a, b, c, d) in group:
        yield normalize(a[w[i]], b[w[j]], c[w[k]], d[w[l]])


def reps(pi):
    pool = set(candidates(pi))
    group = list(actions(pi))
    for w in sorted(pool):
        if w not in pool:
            continue
        orbit = set(images(w, group))
        assert orbit <= pool and w in orbit
        pool -= orbit
        yield (pi, *(WORDS[i] for i in w))
    assert not pool


def encode(t):
    return ' '.join(''.join(map(str, w)) for w in t)


if __name__ == '__main__':
    for pi in cycles():
        for t in reps(pi):
            print(encode(t))
