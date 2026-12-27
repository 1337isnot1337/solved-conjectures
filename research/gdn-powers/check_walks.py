"""Small exact checks for the determinant expansion and first-return assignment."""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import prod


def det(a):
    if not a:
        return 1
    if len(a) == 1:
        return a[0][0]
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, col)) for col in cols] for r in a]


def numerator_test(a, shift):
    n = len(a)
    b = [[x + shift * (i == j) for j, x in enumerate(row)]
         for i, row in enumerate(a)]
    assert det(b) > 0
    p = a
    for _ in range(2*n-4):
        p = multiply(p, a)
    # Solve each row of X (A+uI) = A^(2n-3) by replacing a row.
    for row in p:
        for j in range(n):
            assert det(b[:j] + [row] + b[j+1:]) >= 0


def cycles(a):
    n = len(a)
    for length in range(2, n+1):
        for c in permutations(range(n), length):
            if min(c) != c[0]:
                continue
            weight = prod(a[c[i-1]][x] for i, x in enumerate(c))
            if weight:
                yield frozenset(c), weight


def determinant_test(a):
    n = len(a)
    full = frozenset(range(n))
    cs = list(cycles(a))
    sets = [frozenset(s) for i in range(n+1) for s in combinations(range(n), i)]
    families = []
    for j in range(1, n//2+1):
        for family in combinations(cs, j):
            used = frozenset().union(*(s for s, _ in family))
            if len(used) == sum(len(s) for s, _ in family):
                families.append((family, full-used, prod(w for _, w in family)))
    # Degree at most n. Compare at n+1 distinct integers.
    for x in range(-1, n):
        poly = {s: det([[x*(i == j)-a[i][j] for j in s] for i in s]) for s in sets}
        for s in sets:
            lhs = prod(x-a[i][i] for i in s)*poly[full-s] - poly[full]
            rhs = sum(w * poly[left] for family, left, w in families
                      if all(c & s for c, _ in family))
            assert lhs == rhs


def words(n, k):
    if k == 0:
        for i in range(n):
            yield (i,)
        return
    for pre in words(n, k-1):
        for i in range(n):
            if i != pre[-1]:
                yield pre + (i,)


def blocks(w, start, step, peak):
    seq = []
    i = start
    while w[i] != peak:
        stop = i
        t = i + step
        while w[t] != peak:
            if w[t] == w[i]:
                stop = t
            t += step
        seq.append((min(i, stop), max(i, stop)))
        i = stop + step
    return seq, i


def encode(w, m):
    v = max(w)
    left, first = blocks(w, 0, 1, v)
    right, last = blocks(w, len(w)-1, -1, v)
    spans = left + [(first, last)] + right[::-1]
    assert len(spans) <= m+2
    if len(spans) == m+1:
        return None
    merged = len(spans) == m+2
    if merged:
        a, b = [i for i, (p, _) in enumerate(spans) if w[p] == v-1]
        spans = spans[:a] + [(spans[a][0], spans[b][1])] + spans[b+1:]
    r = tuple(w[p] for p, _ in spans)
    peak = max(r)
    assert len(r) <= m and r.count(peak) == 1
    p = r.index(peak)
    assert len(set(r[:p])) == p and len(set(r[p+1:])) == len(r)-p-1
    returns = []
    alpha = []
    for i, j in spans:
        assert w[i] == w[j]
        ends = [x for x in range(i, j+1) if w[x] == w[i]]
        excursion = tuple(w[a+1:b+1] for a, b in zip(ends, ends[1:]))
        returns.append(excursion)
        alpha.append(len(excursion))
    # The short word and these lists must reconstruct every visited vertex.
    assert tuple(x for v, es in zip(r, returns) for x in (v,) + sum(es, ())) == w
    kept = sum(x <= peak for x in w[:-1]) - (len(r)-1)
    assert kept >= sum(alpha) and kept >= m+1-len(r)
    alpha[p] += kept - sum(alpha)
    pivot = returns.pop(p)
    return (r, tuple(alpha), tuple(returns)), pivot, merged


def prefix_test(n):
    m = 2*n-3
    groups = defaultdict(list)
    count = boundary = 0
    for k in range(m+1, m+5):
        for w in words(n, k):
            assignment = encode(w, m)
            if assignment is not None:
                key, pivot, merged = assignment
                groups[key].append(pivot)
                count += 1
                boundary += merged
    for pivots in groups.values():
        pivots.sort()
        for a, b in zip(pivots, pivots[1:]):
            assert a != b[:len(a)]
    assert boundary
    print('vertices', n, 'assignments', count, 'two Hamiltonian paths', boundary)


def main():
    samples = 0
    for n in (3, 4):
        arcs = list(permutations(range(n), 2))
        for mask in range(1 << len(arcs)):
            if n == 4 and mask % 37 and mask != (1 << len(arcs))-1:
                continue
            a = [[0]*n for _ in range(n)]
            for b, (i, j) in enumerate(arcs):
                if (mask >> b) & 1:
                    a[i][j] = 1+(i+2*j) % 3
            for i in range(n):
                a[i][i] = sum(a[i])
            determinant_test(a)
            for shift in (1, 3, 11):
                numerator_test(a, shift)
            samples += 1
        prefix_test(n)
    print('diagonally dominant matrices', samples)
    for n in range(3, 9):
        # A directed n-cycle with one bypass. Its only nonloop
        # cycles have n and n-1 vertices.
        a = [[0]*n for _ in range(n)]
        for i in range(n):
            a[i][i] = 4*(i+1)
            a[i][(i+1) % n] = 1
        a[0][2] = 2
        def char(x):
            return det([[x*(i == j)-a[i][j] for j in range(n)] for i in range(n)])
        for i in range(n):
            d = a[i][i]
            assert char(d-1)*char(d+1) < 0
        assert sorted(map(lambda x: len(x[0]), cycles(a))) == [n-1, n]
        for shift in (1, 3, 11):
            numerator_test(a, shift)
    print('long-cycle orders 3 through 8')


if __name__ == '__main__':
    main()
