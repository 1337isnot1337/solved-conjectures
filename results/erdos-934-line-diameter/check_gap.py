"""Exact finite checks for GAP.md. Run with Python >= 3.10."""
from fractions import Fraction as R
from itertools import combinations, product
from check import bits, graph, pairs


def check(adj, k):
    n = len(adj)
    vertices = range(n)
    cells = list(product(vertices, repeat=2))
    edges = pairs(adj)
    m = len(edges)
    deg = [a.bit_count() for a in adj]
    d = max(deg)
    pi = [R(z, 2*m) for z in deg]
    p = R(d**(k+1), 2*m)

    def step(h):
        return {(x, y): sum(h[z, y] for z in bits(adj[x])) / deg[x]
                for x, y in cells}

    def avg(h):
        return sum(pi[x]*pi[y]*h[x, y] for x, y in cells)

    densities = [{(x, y): (x == y)/pi[x] for x, y in cells}]
    for _ in range(k+1):
        densities.append(step(densities[-1]))
    s = {i: R(v > 0) for i, v in densities[k].items()}
    bad = sum(not any(s[x, y] for x in e for y in f)
              for e in edges for f in edges)
    gamma = R(bad, m*m)
    left = step(s)
    right = {(x, y): left[y, x] for x, y in cells}
    u = {i: p*densities[k+1][i] for i in cells}
    assert all(u[i] >= max(left[i], right[i]) for i in cells)
    delta = p-avg(s)
    eps = (3*p-1)/2
    eta = eps + gamma
    assert delta >= 0
    assert delta/2 + avg({i: u[i] if s[i] else (left[i]+right[i]-1)**2/2
                          for i in cells}) <= eta
    assert avg({i: (left[i]-(1-s[i])/2)**2 for i in cells}) <= eta

    f = {i: 3*s[i]-1 for i in cells}
    z = {(x, y): sum(pi[v]*f[x, v]*f[y, v] for v in vertices)
         for x, y in cells}
    q = {i: z[i]**2 for i in cells}
    pf = step(f)
    assert avg({i: f[i]*pf[i] for i in cells}) == (
        -1-4*eps+6*delta+9*avg({i: s[i]*left[i] for i in cells}))
    current = f
    for kernel in densities:
        assert avg({i: kernel[i]*z[i] for i in cells}) == avg(
            {i: f[i]*current[i] for i in cells})
        current = step(current)
    moments = [avg({i: kernel[i]*q[i] for i in cells}) for kernel in densities]
    if k % 2:
        assert moments[k+1] >= avg(q)
    else:
        c = R(1, 4)
        assert moments[k] >= (k*c**(k-1)*moments[1] - (k-1)*c**k*moments[0]
                              + (1-(1+3*k)*c**k)*avg(q))
    if eps >= 0:
        assert eta >= R(1, 800*4**k)
    return not bad


if __name__ == "__main__":
    examples = []
    for size in range(2, 5):
        possible = list(combinations(range(size), 2))
        for mask in range(1 << len(possible)):
            g = graph(size, (possible[i] for i in bits(mask)))
            if all(g):
                examples.append(g)
    for size in (5, 7, 9):
        examples.append(graph(size, ((i, (i+1) % size) for i in range(size))))
    for length in range(1, 7):
        tested = sum(check(g, length) for g in examples)
        print(f"k={length}, verified {len(examples)} examples, {tested} with no failures")
