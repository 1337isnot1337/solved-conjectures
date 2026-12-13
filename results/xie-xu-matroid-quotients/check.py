"""Small exact checks for the two elementary quotient inequalities."""
from itertools import product
from math import prod


def subsets(n):
    return range(1 << n)


def downsets(n):
    if n == 0:
        return [frozenset(), frozenset([0])]
    prev = downsets(n - 1)
    return [a | frozenset(s | (1 << (n-1)) for s in b)
            for a in prev for b in prev if b <= a]


def augmentation(f, n, gap):
    for s in f:
        extensions = sum(1 << i for i in range(n)
                         if not (s >> i) & 1 and s | (1 << i) in f)
        if any(t.bit_count() >= s.bit_count() + gap and not (t & extensions)
               for t in f):
            return False
    return True


def rank(f, n):
    return [max(t.bit_count() for t in f if t & s == t) for s in subsets(n)]


def quotient(u, v, n, gap):
    diff = [x-y for x, y in zip(u, v)]
    return diff[-1] <= gap and all(diff[s] <= diff[s | (1 << i)]
                                   for s in subsets(n) for i in range(n))


def totals(f, weights):
    row = [0] * (len(weights) + 1)
    for s in f:
        row[s.bit_count()] += prod(w for i, w in enumerate(weights) if (s >> i) & 1)
    return row


def entry(row, j):
    return row[j] if 0 <= j < len(row) else 0


def step(a, h):
    # The first supporting inequality after clearing denominators.
    n = len(a)-1
    for k in range(1, n+1):
        ell = n+1-k
        r, s = h[k-1:k+1]
        assert ((k+1)*ell*entry(a, k+1)*r*r + (ell+1)*k*a[k-1]*s*s
                <= 2*k*ell*a[k]*r*s)


def ulc(row):
    n = len(row)-1
    for k in range(1, n):
        assert (k*(n-k)*row[k]**2
                >= (k+1)*(n-k+1)*row[k-1]*row[k+1])


def check_small(n):
    families = [f for f in downsets(n) if f and augmentation(f, n, 1)]
    ranks = {f: rank(f, n) for f in families}
    edges = [(a, h) for a, h in product(families, repeat=2)
             if quotient(ranks[a], ranks[h], n, 1)]
    triples = [(a, h, c) for a, h in edges for j, c in edges if h == j]
    assert {(a, c) for a, _, c in triples} == {
        (a, c) for a, c in product(families, repeat=2)
        if quotient(ranks[a], ranks[c], n, 2)}
    for a, h, c in triples:
        marker = 1 << n
        system = a | {s | marker for s in c}
        assert augmentation(system, n+1, 2)
        middle_rank = [min(x, y+1) for x, y in zip(ranks[a], ranks[c])]
        assert quotient(ranks[a], middle_rank, n, 1)
        assert quotient(middle_rank, ranks[c], n, 1)
        assert middle_rank in ranks.values()
    for weights in ([1]*n, [2, 3, 5, 11][:n]):
        kinds = {s & k for s in families for k in families}
        rows = {f: totals(f, weights) for f in kinds}
        for a, h in edges:
            for extra in families:
                left, right = rows[a & extra], rows[h & extra]
                step(left, right)
                step(right[::-1], left[::-1])
        for a, _, c in triples:
            for weight in (1, 7):
                ulc([x+weight*y for x, y in zip(rows[a]+[0], [0]+rows[c])])
    print(n, "ordinary points,", len(families), "matroids,", len(edges),
          "steps,", len(triples), "flags,", 2*len(families)*len(edges),
          "filtered steps including both weight choices")


def examples():
    # Six two-point groups and one singleton.
    n = 13
    def excess(s):
        return sum((s >> (2*i)) & 3 == 3 for i in range(6))
    def system(limit):
        return {s for s in subsets(n) if excess(s) <= limit}
    a, h, c = (system(j) for j in (2, 1, 0))
    f = a | {s | (1 << n) for s in c}
    full = (1 << (n+1))-1
    pairs = [sum(s.bit_count() == k and full ^ s in f for s in f)
             for k in (6, 7)]
    assert pairs == [496, 512] and 7*pairs[1] < 8*pairs[0]
    weights = [j*j+1 for j in range(1, n+1)]
    p, q, r = (totals(g, weights) for g in (a, h, c))
    step(p, q)
    step(r[::-1], q[::-1])
    ulc(totals(f, weights+[53]))
    # A second marker has the intermediate matroid as its link.
    two = f | {s | (2 << n) for s in h}
    actual = totals(two, weights+[53, 17])
    assert actual[-1] == 0
    ulc(actual[:-1])
    print("antipodal counts", pairs, "and both weighted examples passed")


if __name__ == "__main__":
    for n in range(1, 5):
        check_small(n)
    examples()
