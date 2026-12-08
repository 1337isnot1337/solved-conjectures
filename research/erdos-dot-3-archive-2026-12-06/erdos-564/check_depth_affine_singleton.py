"""Exhaust matrices through order four for the rank-cut trichotomy."""
from itertools import combinations, product
from check_two_node_iid import lca


def dot(a, b):
    return (a & b).bit_count() % 2


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def witness(A, r):
    m = len(A)
    for k in range(1, m):
        suffix = ((1 << m) - 1) ^ ((1 << k) - 1)
        js = []
        for j in range(k):
            if rank([A[t] & suffix for t in js + [j]]) > len(js):
                js.append(j)
            if len(js) == r:
                return "cut", js, [x for x in range(1 << m) if x & ~suffix == 0]
    js, ys = [], []
    for k in range(0, m - 2*r + 1, 2*r):
        I = range(k, k + 2*r)
        domain = [x << k for x in range(1 << (2*r))]
        low = [x for x in domain if all(not dot(A[j], x) for j in I)]
        if len(low) >= 1 << r:
            return "kernel", low, I
        y, j = next((x, j) for x in domain if all(not dot(A[t], x) for t in js)
                    for j in I if dot(A[j], x))
        js.append(j)
        ys.append(y)
    return "blocks", js, ys


def reverse(x, m):
    return int(f"{x:0{m}b}"[::-1], 2)


def check_comb(A, js, witnesses, mode):
    m = len(A)
    levels = len(js)
    state = sum(A)
    for color in (0, 1):
        leaves = [0]
        for i, j in enumerate(js):
            tail = js[i + 1:]
            if mode == "cut":
                available = witnesses
            else:
                available = [0]
                for y in witnesses[i + 1:]:
                    available.extend([x ^ y for x in available])
            # Arbitrary offsets b(u,v) on the chosen zero spine.
            want = [color ^ ((state >> ((j + t) % (m+1))) + j*t & 1) for t in tail]
            x = next((1 << j) ^ y for y in available
                     if [dot(A[t], (1 << j) ^ y) for t in tail] == want)
            leaves.append(reverse(x, m))
        assert len(set(leaves)) == levels + 1
        for x, y, z in combinations(sorted(leaves), 3):
            a, b = lca(x, y, m), lca(y, z, m)
            v, singleton = (a, z) if a[0] > b[0] else (b, x)
            u = lca(x, z, m)
            j, t = u[0], v[0]
            assert color == dot(A[t], reverse(singleton, m)) ^ (((state >> ((j+t) % (m+1))) + j*t) & 1)


if __name__ == "__main__":
    counts = dict(cut=0, kernel=0, blocks=0)
    for m in (2, 3, 4):
        for A in product(range(1 << m), repeat=m):
            mode, B, C = witness(A, 1)
            if mode == "kernel":
                assert len(B) >= 2
                assert all(not dot(A[j], x) for j in C for x in B)
            else:
                check_comb(A, B, C, mode)
            counts[mode] += 1
    for m, r in [(12, 2), (18, 2), (16, 3)]:
        A = tuple(1 << i for i in range(m))
        mode, B, C = witness(A, r)
        assert mode == "blocks"
        check_comb(A, B, C, mode)
    print(counts)
