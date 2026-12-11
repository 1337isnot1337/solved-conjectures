"""Checks for the girth-ten matrix reduction. Python 3.10+."""
from itertools import product


def square(matrix):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*matrix)]
            for row in matrix]


def girth_ten(adj):
    """Build the part matrix, independently counting the missed endpoints."""
    n = len(adj)
    d = len(adj[0])
    z = d-1
    assert all(len(row) == d for row in adj)
    assert all(x in adj[y] and (x-y) % 2 for x, row in enumerate(adj) for y in row)
    a = n//2-sum(z**i for i in range(5))
    part = range(0, n, 2)
    b = []
    for root in part:
        frontier = [(None, root)]
        reached = set()
        for i in range(5):
            if i % 2 == 0:
                for _, y in frontier:
                    assert y not in reached
                    reached.add(y)
            frontier = [(y, w) for x, y in frontier for w in adj[y] if w != x]
        row = [int(v not in reached) for v in part]
        assert sum(row) == a
        b.append(row)
    s = [[len(adj[u] & adj[v]) for v in part] for u in part]
    y = [[2*x-3*z*(i == j) for j, x in enumerate(row)]
         for i, row in enumerate(s)]
    s2, y2 = square(s), square(y)
    for i, j in product(range(n//2), repeat=2):
        assert b[i][j] == 1-s2[i][j]+3*z*s[i][j]-z*z*(i == j)
        assert y2[i][j] == 5*z*z*(i == j)+4-4*b[i][j]
        assert y[i][j] == 2-z if i == j else y[i][j] in (0, 2)
    print(f"n={n}, d={d}, row sum of the missing-pair matrix = {a}")


if __name__ == "__main__":
    for n in (10, 12, 14, 20):
        girth_ten([{(i-1) % n, (i+1) % n} for i in range(n)])
    # First order-five LCF description at mathworld.wolfram.com/HarriesGraph.html
    skips = [-35, -27, 27, -23, 15, -15, -9, -35, 23, -27, 27, 9, 15, -15]*5
    girth_ten([{(i-1) % 70, (i+1) % 70, (i+skip) % 70}
               for i, skip in enumerate(skips)])
