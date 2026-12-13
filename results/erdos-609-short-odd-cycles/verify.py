"""Exact spot checks of the double-cover argument. No external packages."""

from collections import deque
from itertools import combinations


def distances(graph, start):
    d = {start: 0}
    queue = deque([start])
    while queue:
        x = queue.popleft()
        for y in graph[x]:
            if y not in d:
                d[y] = d[x] + 1
                queue.append(y)
    return d


def check_cover(n):
    """Use q=1/4, X_z=(z+1)^2 and scale each f by 2^(2n)."""
    pairs = list(combinations(range(n), 2))
    tested = 0
    for mask in range(1 << len(pairs)):
        cover = [set() for _ in range(2 * n)]
        for i, (x, y) in enumerate(pairs):
            if mask & (1 << i):
                for a, b in [(x, y + n), (y, x + n)]:
                    cover[a].add(b)
                    cover[b].add(a)
        for z in range(n):
            d = distances(cover, z)
            # Compute u separately from f, directly from parity-weighted distances.
            u = [(z + 1)**2 * sum((-1)**d[v] * 4**(2*n - d[v])
                                     for v in (x, x+n) if v in d)
                 for x in range(n)]
            f = [(z + 1) * (1, 1, -1, -1)[d[v] % 4] * 2**(2*n - d[v])
                 if v in d else 0 for v in range(2 * n)]
            for x in range(n):
                for w in cover[x]:
                    y = w - n
                    product = f[x] * f[y+n] + f[x+n] * f[y]
                    if 2 * (u[x] + u[y]) != 3 * product:
                        raise ArithmeticError((mask, z, x, y))
                    tested += 1
    return 1 << len(pairs), tested


def gamma(j, v):
    """Apply Z in lower bits and a swap in bit j of a tensor basis."""
    out = [0] * len(v)
    for x, value in enumerate(v):
        sign = (-1)**((x & ((1 << j) - 1)).bit_count())
        out[x ^ (1 << j)] = sign * value
    return out


def check_clifford(n):
    for x in range(1 << n):
        e = [int(i == x) for i in range(1 << n)]
        for j in range(n):
            w = gamma(j, e)
            if w[x] or gamma(j, w) != e:
                raise ArithmeticError((x, j))
            for k in range(j):
                if gamma(k, w) != [-a for a in gamma(j, gamma(k, e))]:
                    raise ArithmeticError((x, j, k))


if __name__ == '__main__':
    check_clifford(5)
    graphs, triples = check_cover(5)
    if (graphs, triples) != (1024, 51200):
        raise ArithmeticError((graphs, triples))
    print(f'Clifford relations in dimension 32, {graphs} graphs, '
          f'{triples} ordered edge and centre checks passed')
