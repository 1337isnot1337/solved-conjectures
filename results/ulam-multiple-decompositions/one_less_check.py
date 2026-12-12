"""Exact row and link checks on finite supermodular profiles in the q-input strip."""

from collections import Counter
from itertools import combinations
from random import Random


def trials(q):
    rng = Random(713+q)
    r, F = q+1, q*q
    C, V = F-1, (1 << r)-1
    points = [1 << i for i in range(r)]
    by_size = [[s for s in range(V+1) if s.bit_count() == j] for j in range(r+1)]

    def table(*terms):
        # Convex functions of intersection size, with nonnegative linear combinations.
        w = [sum(c*max(0, (s & mask).bit_count()-p)
                 for c, mask, p in terms) for s in range(V+1)]
        assert w[-1] == F
        return w

    heavy = table((C, 1, 0), (1, V-1, q-1))
    light = table((q, 1, 0), (q, V, 2))
    flat = table((q, V, 1))
    spread = table((F//2, V, r-2), (F % 2, V, r-1))
    systems = [spread, flat]
    for j in range(2, r):
        for h in (1, F//3, F//2, C-q, C):
            systems.append(table((h, (1 << j)-1, j-1), (F-h, V, r-1)))
            systems.append(table((h, (1 << j)-1, j-1), (F-h, V-1, r-2)))
        for h in (q, F//(j-1)):
            systems.append(table((h, (1 << j)-1, 1), (F-h*(j-1), V, r-1)))
    # Discard any profile with a conditional increment above C.
    systems = [w for w in systems if min(w[V-x] for x in points) >= 1]
    families = [[heavy, flat]+[spread]*(q-2)]
    # Full triple, near-total triple, and competing triple and four-set marks.
    double = table((F//2, 1, 0), (F-F//2, 2, 0))

    def local(j):
        m = (1 << j)-1
        return table((1, m, j-2), (F-2, m, j-1))

    for h in range(q-2, F//2):
        for mask, j in [(3, 1), (7, 2)]:
            B = table((h, mask, j), *((1, V-p, r-2) for p in points if mask & p),
                      (F-h-j-1, V, r-1))
            for tight in [local(3), table((1, 7, 1), (F-3, 7, 2), (1, V, r-1))]:
                families.append([double, tight, B]+[spread]*(q-3))
                families.append([double, tight, B, local(4)]+[spread]*(q-4))
    for u in range(q, F):
        B = table((u, 3, 1), (F-u, V-1, r-2))
        families.append([heavy, B]+[spread]*(q-2))
    anchors = [heavy, light]
    for h in range(q, C):
        anchors.append(table((h, 1, 0), (F-h, V-1, q-1)))
        anchors.append(table((h, 1, 0), (F-h, 2, 0)))
    for _ in range(500):
        A = rng.choice(anchors)
        families.append([A]+[rng.choice(systems) for _ in range(rng.randrange(q))]
                        +[spread]*(q-1))
    counts = Counter()
    for family in families:
        w = family[:q]
        M = [[max(f[s] for s in sets) for sets in by_size] for f in w]
        D = [j*C-sum(m[j] for m in M) for j in range(r+1)]
        u = M[0][1]
        e = sorted(w[0][x] for x in points)[-2]
        if min(D[1:r]) < C-u or 2*min(D[3:r]) < F-2:
            continue
        if D[2] < C-e and any(m[2] for m in M[1:]):
            if M[0][2] != u or e or sum(m[2] > 0 for m in M[1:]) > 1:
                continue
        if any(sum(F-m[b] > D[b] and m[b+1] == F for m in M) > 1 for b in range(1, q)):
            continue
        if u == C and any(all(f[s] == q for s in by_size[2]) for f in w[1:]):
            # Test the switched links for each choice of their common centre index.
            for centre in points:
                links = [f for f in w[1:] if not all(f[s] == q for s in by_size[2])]
                L = [[f[s | centre] for s in range(V+1)] for f in links]
                L += [[w[0][s | 1]-C for s in range(V+1)]]
                maxima = [[max(f[s] for s in sets if not s & c) for sets in by_size[:-1]]
                          for f, c in zip(L, [centre]*len(links)+[1])]
                E = [b*(C-q)-sum(m[b] for m in maxima) for b in range(q)]
                assert min(E[1:]) > 0
                for f, m, c in zip(L, maxima, [centre]*len(links)+[1]):
                    assert any(all(f[s | y]-m[b] < q+E[b] for b in range(1, q)
                                   for s in by_size[b] if not s & (c | y))
                               for y in points if y != c)
            counts["links"] += 1
            continue

        small = 2*(D[2]+q) <= F
        marks = {}
        for i in range(1, q):
            for b in range(2, q):
                for s in by_size[b+1]:
                    mark = w[i][s]-M[i][b] >= D[b]+q
                    if b == 2 and small:
                        mark = M[i][2] == 0 and 2*w[i][s] > F
                    if mark:
                        assert i not in marks
                        marks[i] = s
        if marks:
            counts["with mark"] += 1
        if small:
            counts["modified"] += 1

        x = max(points, key=w[0].__getitem__)
        y = min(points, key=w[0].__getitem__)
        orders = [[y, x]+[z for z in points if z not in (x, y)]]
        free = None
        for i in range(1, q):
            f = w[i]
            T = marks.get(i, 0)
            if f[T] == F and T.bit_count() == 3:
                assert free is None
                free = i
                orders.append([])
                continue
            pair = max(by_size[2], key=f.__getitem__) if small and M[i][2] else 0
            choices = [(y, z) for y in points if not T & y and (f[T] == F or f[V-y] < F)
                       for z in points if y != z and not z & pair and f[y | z] < C+q-u]
            assert choices
            y, z = rng.choice(choices)
            orders.append([y, z]+[p for p in points if p not in (y, z)])
        if free is not None:
            counts["full triple"] += 1
            T = marks[free]
            y = next(p for p in points if p & T and w[free][V-p] < F)
            a, b = min(combinations(range(1, r), 2),
                       key=lambda ab: sum(f[o[ab[0]] | o[ab[1]]] for o, f in zip(orders, w) if o))
            rest = iter(p for p in points if not p & T)
            mates = iter(p for p in points if p & T and p != y)
            orders[free] = [y]+[next(mates) if j in (a, b) else next(rest) for j in range(1, r)]
        for S in range(1 << q):
            masks = [sum(row[j+1] for j in range(q) if S >> j & 1) for row in orders]
            total = sum(f[s] for f, s in zip(w, masks))
            for row, f, s in zip(orders, w, masks):
                assert total+f[s | row[0]]-f[s] < S.bit_count()*C+q
        counts["ordinary"] += 1
    return counts


if __name__ == "__main__":
    for q in range(4, 8):
        print("q", q, dict(trials(q)))
