"""Check left translation and offset counts on exact noncommutative labels."""

from collections import Counter
from random import Random


def mul(g, h, m):
    x, e = g
    y, f = h
    return (x + (-1 if e else 1)*y) % m, e ^ f


def inv(g, m):
    x, e = g
    return (x if e else -x) % m, e


def check(labels, points, m):
    n = len(labels)
    index = {x: i for i, x in enumerate(labels)}
    dist = [[(x-u)**2 + (y-v)**2 for u, v in points] for x, y in points]
    cells = Counter((mul(inv(g, m), h, m), dist[i][j])
                    for i, g in enumerate(labels) for j, h in enumerate(labels)
                    if i != j)
    lhs = sum(v*v for v in cells.values())
    rhs = size_sum = 0
    for s0 in range(m):
        for flip in range(2):
            s = s0, flip
            matches = [(i, index[im]) for i, g in enumerate(labels)
                       if (im := mul(s, g, m)) in index]
            size_sum += len(matches)
            rhs += sum(dist[i][j] == dist[ii][jj]
                       for i, ii in matches for j, jj in matches if i != j)
    assert size_sum == n*n
    assert lhs == rhs
    return lhs > n*(n-1)


def main():
    rng = Random(65704)
    grid = [(x, y) for x in range(10) for y in range(10)]
    nontrivial = 0
    for _ in range(400):
        m = rng.randrange(4, 50)
        n = rng.randrange(5, min(2*m, 30)+1)
        group = [(x, t) for x in range(m) for t in range(2)]
        labels = rng.sample(group, n)
        points = rng.sample(grid, n)
        nontrivial += check(labels, points, m)
    print(f"400 exact dihedral label inventories; {nontrivial} nontrivial")


if __name__ == "__main__":
    main()
