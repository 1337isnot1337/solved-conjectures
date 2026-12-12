"""Check the stability and exceptional-pair counts in MARKED.md using Python 3.10+."""
from fractions import Fraction as R
from itertools import combinations, product
from check import bits, graph, pairs


def advance(row, adj):
    return [sum(row[i] for i in bits(neighbors)) for neighbors in adj]


def walks(adj, x, k):
    row = [int(i == x) for i in range(len(adj))]
    for _ in range(k):
        row = advance(row, adj)
    return row


def failures(edges, kernel):
    return sum(not any(kernel[x][y] for x in e for y in f)
               for e in edges for f in edges)


def check(ambient, marked, k):
    n = len(ambient)
    edges = pairs(marked)
    reachable = [walks(ambient, i, k) for i in range(n)]
    if failures(edges, reachable):
        return False
    h = [r.bit_count() for r in marked]
    j = max(h)
    d = max(r.bit_count() for r in ambient)
    m = len(edges)
    p = R(d**(k+1), 2*m)
    eps = (3*p-1)/2
    pi = [R(v, 2*m) for v in h]
    x = h.index(j)
    support = set(i for i in range(n) if reachable[x][i])
    w = [int(marked[x] >> i & 1) for i in range(n)]
    for _ in range(k):
        w = advance(w, ambient)
    slack = 0
    for y in range(n):
        count = sum(z in support for z in bits(marked[y]))
        a = R(w[y], j)
        b = R(min(w[y], count), j)
        q = R((h[y]-count) if y not in support else 0, j)
        g = min(1, max(0, 2*a-R(1, 2)))
        loss = 3*a/2-b-q*g
        assert loss >= (a-b)/6+(1-R(h[y], j))*g
        slack += loss
    budget = (d+R(j, 2))*d**k-m
    assert budget >= j*slack+R(3, 2)*(j*d**k-sum(w))
    beta = sum(pi[i]*(1-R(h[i], d)) for i in range(n))
    assert beta <= 64*eps
    inside = [walks(marked, i, k) for i in range(n)]
    missing = sum(pi[i]*pi[z] for i, z in product(range(n), repeat=2)
                  if reachable[i][z] and not inside[i][z])
    gamma = R(failures(edges, inside), m*m)
    assert gamma <= 4*missing <= 4*p*k*beta
    return True


if __name__ == "__main__":
    possible = list(combinations(range(4), 2))
    settings = []
    for colors in product((0, 1, 2), repeat=len(possible)):
        if 2 in colors:
            g = graph(4, (e for e, c in zip(possible, colors) if c))
            h = graph(4, (e for e, c in zip(possible, colors) if c == 2))
            settings.append((g, h))
    for length in range(1, 5):
        print(f"k={length}, qualifying marked graphs "
              f"{sum(check(g, h, length) for g, h in settings)}")
