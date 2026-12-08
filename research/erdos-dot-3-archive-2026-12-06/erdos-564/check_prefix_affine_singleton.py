"""Construct rank-cut certificates for actual prefix-dependent rows."""
from itertools import combinations
from random import Random
from check_two_node_iid import lca
from check_depth_affine_singleton import dot, rank, reverse


def witness(A, m, r):
    for k in range(1, m):
        mask = ((1 << m) - 1) ^ ((1 << k) - 1)
        for p in range(1 << k):
            js = []
            for j in range(k):
                v = (j, p >> (k-j))
                if rank([A[u] & mask for u in js + [v]]) > len(js):
                    js.append(v)
                if len(js) == r:
                    return "cut", js, p << (m-k), [x << k for x in range(1 << (m-k))]
    js, ys, p = [], [], 0
    for k in range(0, m-2*r+1, 2*r):
        nodes = [(j, (p << (j-k)) + t)
                 for j in range(k, k+2*r) for t in range(1 << (j-k))]
        D = [x << k for x in range(1 << (2*r))]
        W = [x for x in D if all(not dot(A[v], x) for v in nodes)]
        if len(W) >= 1 << r:
            return "kernel", nodes, p << (m-k), W
        v, y = next((v, y) for y in D if all(not dot(A[u], y) for u in js)
                    for v in nodes if dot(A[v], y))
        js.append(v)
        ys.append(y)
        p = v[1] << (k+2*r-v[0])
    return "blocks", js, p << (m-(m//(2*r))*(2*r)), ys


def check(A, m, r, offset, node_sum=False):
    mode, J, backbone, W = witness(A, m, r)
    if mode == "kernel":
        assert len(W) >= 1 << r and all(not dot(A[v], y) for v in J for y in W)
        return mode
    def value(u, v, x):
        return dot(A[v] ^ (A[u] if node_sum else 0), x) ^ offset(u,v)
    for color in (0, 1):
        z = reverse(backbone, m)
        leaves = [z]
        for i, u in enumerate(J):
            j = u[0]
            D = W
            if mode == "blocks":
                D = [0]
                for y in W[i+1:]:
                    D += [x ^ y for x in D]
            x = next(z ^ (1 << j) ^ y for y in D
                     if all(value(u, v, z ^ (1 << j) ^ y) == color for v in J[i+1:]))
            leaves.append(reverse(x, m))
        assert len(set(leaves)) == len(J) + 1
        for x, y, z in combinations(sorted(leaves), 3):
            a, b = lca(x, y, m), lca(y, z, m)
            v, s = (a, z) if a[0] > b[0] else (b, x)
            assert value(lca(x,z,m), v, reverse(s,m)) == color
    return mode


if __name__ == "__main__":
    rng = Random(564)
    counts = dict(cut=0, kernel=0, blocks=0)
    off = lambda u,v: (u[1] + u[0]*v[0] + v[1].bit_count()) & 1
    for m in range(2,10):
        V = [(j,p) for j in range(m) for p in range(1 << j)]
        for trial in range(100):
            r = 1 + trial % (m//2)
            A = {v: rng.getrandbits(m) for v in V}
            outcome = check(A,m,r,off)
            assert check(A,m,r,off,True) == outcome
            counts[outcome] += 1
    m, r = 12, 2
    A = {(j,p): (1 << j) | p for j in range(m) for p in range(1 << j)}
    assert check(A,m,r,off) == "blocks"
    assert check(A,m,r,off,True) == "blocks"
    print(counts)
