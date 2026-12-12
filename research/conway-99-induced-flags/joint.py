"""Exact Boolean moment checks for the second vector. Run via check.py."""
from functools import cache
from itertools import product
from math import comb

import numpy as np


def require(ok):
    if not ok:
        raise ArithmeticError("joint certificate failed")


def signed_control(host, s):
    """Test the signed eigenvector inequality on all nonconstant additive characters."""
    v, k = len(host), host[0].bit_count()
    matrix = np.array([[(a >> i) & 1 for i in range(v)] for a in host])
    points = np.array(list(product(range(3), repeat=2 if v == 9 else 5)))
    count = 0
    for f in points[1:]:
        w = (points @ f + 1) % 3 - 1
        if not np.all(matrix @ w == -s*w):
            continue
        count += 1
        x, y = w < 0, w > 0
        n = int(y.sum())
        p = matrix @ x.astype(int) - s*y
        require(np.array_equal(p, matrix @ y.astype(int) - s*x) and min(p) >= 0)
        require(x.sum() == n and x @ p == y @ p and (x @ p) % 2 == 0)
        e = int(x @ p)//2
        require(int(p.sum()) == (k-s)*n and int(p @ p) == 2*n*n-s*n-(4*s+2)*e)
        require((4*s-6)*e <= 2*n*n-(3*k-2*s+4)*n+2*v)
    require(count == (4 if v == 9 else 110))
    print(v, "signed character checks", count)

    # Exercise the moment checker on actual masks with nonzero joint entries.
    # Pool ordered samples taken from cyclic permutations of one subset.
    root = []
    for i in [0, 1]:
        root.extend([j for j in range(2, v) if host[i] >> j & 1 and j not in root][:3])
    root += [i for i in range(2, v) if i not in root][:7-len(root)]
    samples = []
    for _ in range(len(root)):
        root = root[1:] + root[:1]
        masks = [sum(((a >> j) & 1) << i for i, j in enumerate(root))
                 for u, a in enumerate(host) if u not in root]
        high = [s for s in masks if s.bit_count() >= 3]
        require(len(high) == len(set(high)))
        samples.append(high)
    columns = sorted(set().union(*samples))
    data = np.array([[1] + [int(s in row) for s in columns] for row in samples])
    require(len(samples[0]) >= 2)
    moments(data.T @ data)


def exact_elimination(m):
    """Fraction-free symmetric elimination including zero pivots."""
    a = m.tolist()
    prev = 1
    while a:
        q, *v = a[0]
        require(q >= 0)
        if not q:
            require(not any(v))
            a = [r[1:] for r in a[1:]]
            continue
        new = []
        for x, *row in a[1:]:
            terms = [q*t - x*y for t, y in zip(row, v, strict=True)]
            require(all(t % prev == 0 for t in terms))
            new.append([t//prev for t in terms])
        prev, a = q, new


def positive(m):
    """Certify by subtracting an integer Gram matrix. Fall back on exact elimination."""
    # Scale entries to keep all diagonal entries in [2^59,2^61).
    d = 1 << np.array([(61 - int(x).bit_length())//2 for x in m.diagonal()])
    target = m*d[:, None]*d[None, :]
    proposed = target.astype(float)
    proposed[np.diag_indices(len(m))] -= 2**44
    try:
        l = np.rint(np.linalg.cholesky(proposed))
    except np.linalg.LinAlgError:
        return False
    if not np.all(abs(l) < 1 << 31):
        return False
    l = l.astype(np.int64)
    # At most 512 entries per row. This bounds each squared norm by 2^62
    # even after restoring the discarded bits. Cauchy bounds partial dots.
    require(np.all(((l*l >> 11).sum(axis=1)) < 1 << 50))
    r = target - l @ l.T
    return np.max(np.abs(r)) < 1 << 52 and np.all(2*r.diagonal() > np.abs(r).sum(axis=1))


def moments(m):
    """Check the augmented moment block and every two- and three-variable inequality."""
    require(m.dtype == np.int64 and len(m) <= 512 and np.array_equal(m, m.T))
    b, a, w = m[0, 0], m[0, 1:], m[1:, 1:]
    require(0 < b < 1 << 52 and np.all(a > 0) and np.all(a <= b))
    require(np.all(w >= 0) and np.array_equal(w.diagonal(), a))
    require(np.all(w <= a[:, None]) and np.all(w >= a[:, None]+a[None, :]-b))
    if len(a) >= 3:
        # To fail M_ij+M_ik-M_jk <= a_i, some j != i has 2M_ij > a_i.
        for i, j in zip(*np.where(2*w > a[:, None])):
            if i != j:
                require(np.all(w[i, j]+w[i]-w[j] <= a[i]))
        # To fail a_i+a_j+a_k <= b+M_ij+M_ik+M_jk, take the two largest
        # marginal counts as a_i, a_j. Repeated indices are harmless here.
        for i in np.flatnonzero(3*a > b):
            for j in np.flatnonzero(2*a > b-a[i]+w[i]):
                require(np.all(a[i]+a[j]+a <= b+w[i, j]+w[i]+w[j]))
    if not positive(m):
        exact_elimination(m)
        return 1
    return 0


def replay(data, y, bits, append):
    import pynauty
    graphs, levels, aut, children = data
    t = [a*x for a, x in zip(aut, y, strict=True)]

    def label(g):
        graph = pynauty.Graph(len(g), adjacency_dict={i: list(bits(x)) for i, x in enumerate(g)})
        return pynauty.canon_label(graph)

    @cache
    def old_label(i):
        return label(graphs[i])

    def extensions(r, mask, first):
        # Match the catalogue representative of the one-point extension to
        # this particular labelled copy, then transport second masks.
        g = append(graphs[r], mask)
        tr = [0]*len(g)
        for i, j in zip(old_label(first), label(g), strict=True):
            tr[i] = 1 << j
        require(sorted(tr) == [1 << i for i in range(len(g))])
        for i, row in enumerate(graphs[first]):
            require(sum(tr[k] for k in bits(row)) == g[tr[i].bit_length()-1])
        lo = [sum(tr[k] for k in bits(x)) for x in range(1 << min(len(g), 5))]
        hi = [sum(tr[5+k] for k in bits(x)) for x in range(1 << max(0, len(g)-5))]
        for z, child in children[first]:
            if z.bit_count() >= 3 and t[child]:
                yield lo[z & 31] | hi[z >> 5], t[child]

    blocks = pairs = triples = fallback = 0
    for order in range(3, 10):
        for root in levels[order]:
            flags = {s: i for s, i in children[root] if s.bit_count() >= 3}
            if not t[root] or not flags:
                continue
            blocks += 1
            pairs += comb(len(flags), 2)
            triples += comb(len(flags), 3)
            keep = [s for s in flags if t[flags[s]]]
            if not keep:
                continue
            a = [t[flags[s]] for s in keep]
            row0 = [t[root]] + a
            rows = [row0]
            for mask, x in zip(keep, a, strict=True):
                row = dict.fromkeys(keep, 0)
                row[mask] = x
                for z, cnt in extensions(root, mask, flags[mask]):
                    s = z & ((1 << order) - 1)
                    if s.bit_count() >= 3:
                        row[s] += cnt
                rows.append([x] + list(row.values()))
            fallback += moments(np.array(rows, dtype=np.int64))

    require((blocks, pairs, triples) == (6344, 19238358, 939953383))
    print("blocks, pairs, triples, elimination fallbacks", blocks, pairs, triples, fallback)

    root = 6465
    h = graphs[root]
    require(h == (208, 336, 224, 352, 387, 396, 15, 53, 58))
    require(sorted(x.bit_count() for x in h) == [3]*4 + [4]*5)
    doubles = {s: i for s, i in children[root] if s.bit_count() >= 2}
    require(len(doubles) == 14 and all(s.bit_count() == 2 and t[i] == t[root] for s, i in doubles.items()))
    twice_edges = sum(cnt for s, i in doubles.items() for z, cnt in extensions(root, s, i)
                      if z >> 9 and (z & 511) in doubles)
    require(t[root] == 40 and twice_edges == 944 and twice_edges > 10*t[root])
    print("labelled copies, total double edges, upper bound", t[root], twice_edges//2, 5*t[root])
