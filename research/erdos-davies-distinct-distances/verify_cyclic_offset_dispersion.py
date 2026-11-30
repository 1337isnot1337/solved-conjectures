"""Exact finite checks of the offset autocorrelation identity."""

from collections import Counter
from random import Random


def check(points):
    n = len(points)
    dist = [[(x-u)**2 + (y-v)**2 for u, v in points] for x, y in points]
    cells = Counter((k, dist[i][(i+k) % n])
                    for i in range(n) for k in range(1, n))
    lhs = sum(v*v for v in cells.values())
    rhs = sum(dist[i][j] == dist[(i+s) % n][(j+s) % n]
              for s in range(n) for i in range(n)
              for j in range(n) if i != j)
    assert lhs == rhs
    return lhs > n*(n-1)


def main():
    rng = Random(657)
    repeated = 0
    grid = [(x, y) for x in range(12) for y in range(12)]
    for _ in range(250):
        points = rng.sample(grid, rng.randrange(5, 31))
        repeated += check(points)
        points.sort()
        repeated += check(points)
    print(f"500 exact inventories; {repeated} nontrivial autocorrelations")


if __name__ == "__main__":
    main()
