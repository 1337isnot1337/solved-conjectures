"""Examples with four exceptional colours. Run python3 -IB four_examples.py."""
from itertools import combinations, product
from collections import Counter


if not __debug__:
    raise RuntimeError("Enable assertions")


def example(split):
    # A linear shift, with the shifts at coordinates 4 and 5 then interchanged.
    def pi(i, u):
        if u in (4, 5):
            u = 9-u
        return ((4, 1, -1)[i]*u) % 11

    def v(i, u):
        return 11*(i % 3) + u % 11

    def basic(i, u):
        k = pi(i, u)
        q = [None]*34
        q[33] = v(i, u)
        q[q[33]] = 33
        for d in range(11):
            if d:
                q[v(i, u+d)] = v(i, u-d)
            a, b = v(i+1, d), v(i+2, d+k)
            q[a], q[b] = b, a
        return q

    F = [basic(i, u) for i in range(3) for u in range(11)]

    def swap(row, p, q, steps):
        a, b = v(p, row[p]), v(q, row[q])
        for h in steps:
            for t, d in product(range(3), (h, -h)):
                x = v(t, row[t]+d)
                F[a][x], F[b][x] = F[b][x], F[a][x]

    swap((0, 0, 0), 0, 1, (1, 3))
    swap((3, 1, 2), int(split), int(split)+1, (1, 2, 4))
    for x in range(34):
        assert {m[x] for m in F} == set(range(34)) - {x}
        assert all(m[m[x]] == x for m in F)
    return F


def cycles(a, b):
    left = set(range(34))
    parts = []
    while left:
        x = min(left)
        part = []
        while x in left:
            left.remove(x)
            part.append(x)
            x = a[x] if len(part)%2 else b[x]
        parts.append(part)
    return parts


def unions(parts, k):
    if k == 0:
        yield frozenset()
    elif k > 0 and parts:
        yield from unions(parts[1:], k)
        for s in unions(parts[1:], k-len(parts[0])):
            yield s.union(parts[0])


def measure(split):
    F = example(split)

    def regular(m):
        t = m[33]//11
        return all((i//11 == t) if m[i] == 33 else
                   (m[i]//11 == ((2*t-i//11) % 3)) for i in range(33))

    A = Counter(i//11 for i, m in enumerate(F) if regular(m))
    pairs = Counter()
    prisms = Counter()
    for i, j in combinations(range(33), 2):
        parts = cycles(F[i], F[j])
        pairs.update(unions(parts, 12))
        if sorted(map(len, parts)) == [4, 6, 6, 6, 6, 6]:
            prisms[i] += 1
            prisms[j] += 1
    # A 12-set closed in eight colours occurs at least 28 times.
    assert A == Counter({0: 9+split, 1: 9, 2: 11-split})
    candidates = {s: w for s, w in pairs.items() if w >= 28}
    assert candidates == {frozenset([33, *range(11*i, 11*i+11)]): n*(n-1)//2
                          for i, n in A.items()}
    assert set(range(33)) - set(prisms) == {5}
    print("Regular counts", tuple(A[i] for i in range(3)),
          "distinct 12-sets from pairs", len(pairs),
          "at least 28 pairs", len(candidates), "no prism partner for colour 5")


if __name__ == "__main__":
    for case in (0, 1):
        measure(case)
