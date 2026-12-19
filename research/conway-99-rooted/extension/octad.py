"""First and last steps of the matching octad test. See OCTAD.md."""

import sys
from collections import Counter
from itertools import combinations

from flint import fmpz_mat

singular = 0
N = range(42)
C = range(3, 6)
R = range(6, 9)
G = range(9, 21)
L = (9, 10)
D = range(21, 27)
J = range(27, 42)


def members(q):
    while q:
        bit = q & -q
        yield bit.bit_length() - 1
        q -= bit


def mask(S):
    return sum(1 << i for i in S)


def schur(h):
    # Necessary test on a 40 by 40 principal block. No rank assumption needed.
    chosen = [i for i in N if i not in (2, 26)]
    m = fmpz_mat([[27 * (i == j) + 1 - 9 * ((h[i] >> j) & 1) for j in chosen] for i in chosen])
    try:
        inv, den = m.inv().numer_denom()
    except ZeroDivisionError:
        global singular
        singular += 1

        def full(ids):
            v = [1 - 9 * int(i in ids) for i in chosen]
            M = fmpz_mat([row + [x] for row, x in zip(m.tolist(), v)] + [v + [28]])
            a = M.charpoly()
            return all(a[41 - i] * (-1) ** i >= 0 for i in range(42))

        return full
    assert den > 0
    # Multiply out (1-9x)^t inv (1-9x) for the binary vector x of proposed contacts.
    mat = [[0] * 42 for _ in N]
    for i, ri in enumerate(chosen):
        for j, rj in enumerate(chosen):
            mat[ri][rj] = int(inv[i, j])
    linear = list(map(sum, mat))
    base = 28 * int(den) - sum(linear)
    lin = [18 * a - 81 * mat[i][i] for i, a in enumerate(linear)]

    def ok(ids):
        s = base + sum(lin[i] for i in ids) - 162 * sum(mat[i][j] for i, j in combinations(ids, 2))
        return s >= 0

    return ok


def missing(h):
    assert len(h) == 42
    assert all(not (h[i] >> i & 1) and all((h[j] >> i) & 1 for j in members(h[i])) for i in N)
    rel = [mask(j for j in N if (h[i] & h[j]).bit_count() + ((h[i] >> j) & 1) < 2) for i in N]
    # We need a column covering every positive pair w,g or w,y with w in W.
    target = [rel[w] & mask(range(9, 42)) for w in range(9)]
    check = schur(h)
    d = [0 if i < 9 else (h[i] & mask(C)).bit_count() - (h[i] & mask(R)).bit_count() for i in N]
    o, j = mask(D), mask(J)
    closed = [h[i] | 1 << i for i in N]
    side = {1: mask(C), -1: mask(R)}

    for w in range(3, 9):
        sign = 1 if w < 6 else -1
        hit = 0
        for g in G:
            if not (rel[w] >> g & 1):
                continue
            if d[g] not in (0, sign):
                return "wing"
            # By swapping the first two triangle points the column may be taken on the first fibre.
            avail = rel[w] & rel[g] & rel[0]
            for t in [1] if g in L else [0, 2]:
                for x in combinations(members(avail & o), t):
                    if t == 2 and not (rel[x[0]] >> x[1] & 1):
                        continue
                    yy = avail & j
                    for i in x:
                        yy &= rel[i]
                    n = 3 - (g == 11) - t // 2
                    z = 3 * sign - d[g] - sum(d[i] for i in x)
                    for y in combinations(members(yy), n):
                        if sum(d[i] for i in y) != z:
                            continue
                        if any(not (rel[i] >> l & 1) for i, l in combinations(y, 2)):
                            continue
                        ids = (0, w, g) + x + y
                        once = twice = 0
                        for i in ids:
                            if twice & closed[i]:
                                break
                            twice |= once & closed[i]
                            once |= closed[i]
                        else:
                            if twice & side[sign] == side[sign] and check(ids):
                                hit |= mask(ids)
            if not (hit >> g & 1):
                return "wing"
        if target[w] & ~hit:
            return "other"
    return "pass"


def matchings(group):
    if not group:
        yield ()
        return
    i = group[0]
    for j in group[1:]:
        for rest in matchings(tuple(k for k in group[1:] if k != j)):
            yield ((i, j),) + rest


def representatives(group, twins):
    for m in matchings(group):
        if (9, 10) in m:
            continue
        for bits in range(1, 1 << len(twins)):
            perm = list(range(27))
            for k, (i, j) in enumerate(twins):
                if bits >> k & 1:
                    perm[i], perm[j] = perm[j], perm[i]
            if tuple(sorted(tuple(sorted((perm[i], perm[j]))) for i, j in m)) < m:
                break
        else:
            yield m


def patterns():
    fixed = list(combinations(range(3), 2)) + [(2, g) for g in G]
    fixed += [(i, j) for i in C for j in R if j != i + 3]
    fixed += [(11, w) for w in (3, 4, 6)]
    fixed += list(enumerate((3, 4, 5, 5, 6, 7, 7, 8, 8), 12))
    fixed += list(enumerate((3, 3, 4, 4, 6, 6), 21))

    def graph(pairs):
        h = [0] * 27
        for i, j in pairs:
            h[i] |= 1 << j
            h[j] |= 1 << i
        return h

    base = graph(fixed)
    octads = list(representatives((*L, *D), [L, (21, 22), (23, 24), (25, 26)]))
    fibre = []
    for m in representatives(G, [(14, 15), (17, 18), (19, 20)]):
        if any((base[i] & base[j]).bit_count() > 1 for i, j in m):
            continue
        if not any(i == 11 and j >= 17 for i, j in m):
            continue
        fibre.append(m)
    assert (len(octads), len(fibre)) == (12, 348)
    for t in octads:
        for m in fibre:
            yield graph(fixed + list(t) + list(m))


if __name__ == "__main__":
    if sys.argv[1:] == ["patterns"]:
        for h in patterns():
            print(*h)
    else:
        assert len(sys.argv) == 1
        counts = Counter(missing(list(map(int, line.split()))) for line in sys.stdin)
        print(counts, "singular blocks", singular)
        assert counts == {"wing": 2562, "other": 588} and singular == 1
