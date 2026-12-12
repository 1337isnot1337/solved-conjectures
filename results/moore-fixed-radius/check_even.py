"""Exact checks for both signs of the even Moore gap. Python 3.10+."""
from collections import Counter
from itertools import product


def multiply(left, right):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*right)]
            for row in left]


def check(adj, h):
    n = len(adj)
    d = len(adj[0])
    z, m = d-1, h-1
    assert all(len(row) == d for row in adj)
    assert all(x in adj[y] and (x-y) % 2 for x, row in enumerate(adj) for y in row)
    gap = n//2-sum(z**i for i in range(h))
    sign = 1 if gap >= 0 else -1
    # Enumerate the walks without using the polynomial recurrence.
    walks = [[] for _ in range(h)]
    for root in range(n):
        frontier = [(None, root)]
        reached = [Counter(), Counter()]
        for i in range(h):
            counts = reached[i % 2]
            counts.update(y for _, y in frontier)
            walks[i].append([counts[j] for j in range(n)])
            frontier = [(y, w) for x, y in frontier for w in adj[y] if w != x]
    a = walks[1]
    e = [[sign*(int((i-j) % 2 == m % 2)-x) for j, x in enumerate(row)]
         for i, row in enumerate(walks[m])]
    assert all(min(row) >= 0 and sum(row) == abs(gap) for row in e)
    assert all(max(row) <= 1 for mat in walks[:-1] for row in mat)
    assert multiply(a, e) == multiply(e, a)

    if h in (4, 6):
        s = (m-1)//2
        # Numerator P_m(X)/X in Section 4.
        r = [[sum((-z)**t * walks[2*s-2*t][i][j] for t in range(s+1))
              for j in range(n)] for i in range(n)]
        assert multiply(a, r) == walks[m]
        assert all(abs(r[i][j]-(-z)**s*(i == j)) <= s*z**(s-1)
                   for i, j in product(range(n), repeat=2))
    else:
        assert h == 5
        part = range(0, n, 2)
        s = [[len(adj[u] & adj[v]) for v in part] for u in part]
        y = [[2*x-3*z*(i == j) for j, x in enumerate(row)]
             for i, row in enumerate(s)]
        s2, y2 = multiply(s, s), multiply(y, y)
        for i, j in product(range(n//2), repeat=2):
            b = e[2*i][2*j]
            assert sign*b == 1-s2[i][j]+3*z*s[i][j]-z*z*(i == j)
            assert y2[i][j] == 5*z*z*(i == j)+4-4*sign*b
            assert y[i][j] == 2-z if i == j else y[i][j] in (0, 2)
    print(f"h={h}, n={n}, d={d}, signed excess={2*gap}")


if __name__ == "__main__":
    for h in (4, 5, 6):
        for n in (2*h-2, 2*h, 2*h+2, 4*h):
            check([{(i-1) % n, (i+1) % n} for i in range(n)], h)
    # First order-five LCF description at mathworld.wolfram.com/HarriesGraph.html
    skips = [-35, -27, 27, -23, 15, -15, -9, -35, 23, -27, 27, 9, 15, -15]*5
    for h in (4, 5):
        check([{(i-1) % 70, (i+1) % 70, (i+skip) % 70}
               for i, skip in enumerate(skips)], h)
