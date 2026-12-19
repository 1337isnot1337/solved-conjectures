"""Exact finite exclusions for ROWS.md. Run as documented, with asserts enabled."""

from collections import Counter
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from subprocess import run

from flint import fmpz_mat, fmpz_poly
import numpy as np
import pynauty
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components, maximum_bipartite_matching


def eye(n):
    return np.eye(n, dtype=np.int64)


I = eye(24)


def matrix(h):
    m = eye(12)[np.arange(12) ^ 1]
    return 2 * I + np.block([[m, h], [h.T, m]])


def label(h):
    # Nauty only chooses an order. Store the entire ordered matrix.
    graph = {i: [i ^ 1] for i in range(24)}
    for i, j in np.argwhere(h != 0).tolist():
        graph[i].append(j + 12)
        if h[i, j] == 2:
            graph[len(graph)] = [i, j + 12]
    colors = [set(range(12)), set(range(12, 24))]
    if len(graph) > 24:
        colors.append(set(range(24, len(graph))))
    g = pynauty.Graph(len(graph), adjacency_dict=graph, vertex_coloring=colors)
    p = pynauty.canon_label(g)[:24]
    assert sorted(p[:12]) == list(range(12)) and sorted(p[12:]) == list(range(12, 24))
    return matrix(h)[np.ix_(p, p)].astype(np.uint8).tobytes()


def passes(h):
    k = fmpz_mat((4 * matrix(h) + I).tolist())
    det = int(k.det())
    if det < 0 or isqrt(det) ** 2 != det:
        return False
    for f, multiplicity in k.charpoly().factor()[1]:
        if multiplicity % 2 and len(f(fmpz_poly([0, 0, 1])).factor()[1]) == 1:
            return False
    return True


def matchings(h):
    # Invert H = M P + P N + P on each pair of mate pairs.
    k = len(h) // 2
    blocks = h.reshape(k, 2, k, 2)
    s = blocks.sum(axis=(1, 3))[:, None, :, None]
    p = (s // 3 - blocks[:, ::-1, :, ::-1]).reshape(h.shape)
    if (s % 3).any() or (p < 0).any():
        return None
    assert (p.sum(axis=0) == 1).all() and (p.sum(axis=1) == 1).all()
    m = eye(len(h))[np.arange(len(h)) ^ 1]
    return np.block([[m, p], [p.T, m]])


def enumerate_blocks():
    seen = set()
    blocks = []
    with open("blocks.dat", "wb") as dest:
        run(["./blocks"], stdout=dest, check=True)
    with open("blocks.dat", "rb") as src:
        for count, line in enumerate(src, 1):
            h = (np.frombuffer(line.strip(), np.uint8).astype(np.int64) - 48).reshape(12, 12)
            assert (h >= 0).all() and (h <= 2).all()
            assert (h.sum(axis=0) == 3).all() and (h.sum(axis=1) == 3).all()
            key = min(label(h), label(h.T))
            if key not in seen:
                seen.add(key)
                if passes(h):
                    blocks.append(h)
    print("blocks, classes, rational-square screen:", count, len(seen), len(blocks), flush=True)
    assert (count, len(seen), len(blocks)) == (108336, 3714, 131)
    return blocks


def candidates(h, t):
    code = "".join(map(str, h.ravel()))
    data = run(["./contacts", str(t), code], capture_output=True, check=True).stdout
    words = np.fromstring(data.decode("ascii"), dtype=np.int64, sep=" ").reshape(-1, 6*t)
    return I[words[:, :2*t]].sum(axis=1), I[words[:, 2*t:]].sum(axis=1)


def prune(h):
    l = matrix(h)
    y, z = candidates(h, 1)
    edges = y @ y.T == 0
    a, b = y.T, z.T
    for _ in range(15):
        edges &= y @ b == z @ a
        a = l @ a
        edges &= (z+y) @ b == y @ a
        b = l @ b
    # Every position has to occur either here or in some compatible row.
    while len(y):
        keep = ((edges @ y + y) > 0).all(axis=1)
        if keep.all():
            break
        y, z, edges = y[keep], z[keep], edges[np.ix_(keep, keep)]
    return y, z, edges


def local_assignments(l, y, z, edges, ids):
    # In each component considered, no C contact can straddle the boundary.
    m = len(ids) // 2
    inside = y[:, ids].sum(axis=1)
    assert not (inside == 1).any()
    chosen = []
    checked = set()

    def extend(live):
        i = len(chosen)
        if i == m:
            p = np.r_[ids[:m], 12 + y[chosen, 12:].argmax(axis=1)]
            assert sorted(p.tolist()) == ids.tolist()
            block, images = l[np.ix_(p, p)], z[chosen][:, p]
            assert images.sum() == 4*m
            key = block.tobytes(), images.tobytes()
            if key not in checked:
                checked.add(key)
                yield block, images
            return
        for j in np.flatnonzero(live & (y[:, ids[i]] == 1)):
            chosen.append(j)
            yield from extend(live & edges[j])
            chosen.pop()

    yield from extend(inside == 2)


def projections(l, z):
    # A projected W contact (u, v) on a 6+6 component.
    y = np.tile(eye(6), (1, 2))

    def subsets(m):
        e = eye(6)
        return [0*e[0], *e] + [e[i]+e[j] for i, j in combinations(range(6), 2)
                               if not m[i, j]]

    rows = []
    for a, b in product(subsets(l[:6, :6]), subsets(l[6:, 6:])):
        u = np.r_[a, b]
        totals = z @ u
        ranges = [range(max(0, w-2+b[i]), min(2-a[i], w)+1) for i, w in enumerate(totals)]
        for x in product(*ranges):
            rows.append((u, np.r_[x, totals-x]))
    u, v = np.array(rows).transpose(1, 0, 2)
    a, b = y.T, z.T
    for _ in range(10):
        ok = (v @ a == u @ b).all(axis=1)
        a = l @ a
        ok &= ((v+u) @ b == u @ a).all(axis=1)
        b = l @ b
        u, v = u[ok], v[ok]
    return np.unique(u, axis=0)


def exclude_twelve(l, z):
    u = projections(l, z)
    base = np.array([[1]*6 + [0]*6, [0]*6 + [1]*6])
    y = np.tile(eye(6), (1, 2))
    target = 12*eye(12) + 2 - l - base.T @ base - y.T @ y
    sizes = u.sum(axis=1)
    pairs = u[sizes == 2]
    scarce = np.triu(pairs.T @ pairs == 0, k=1)
    demand = int((target * scarce).sum())
    used = (u @ scarce * u).sum(axis=1)
    cost = sizes * (sizes-2)
    budget = target.sum() - 2*target.trace()
    assert budget == 24
    assert any((cost >= w*used).all() and budget < w*demand for w in (1, 3))
    return demand


def exclude_eight(l, z):
    m = eye(4)[np.arange(4) ^ 1]
    a, h = 2*eye(4)+m, 1-eye(4)
    assert (l == np.block([[a, h], [h, a]])).all()
    assert (z == np.tile(h-m, (1, 2))).all()
    g = np.array([1, 1, -1, -1, -1, -1, 1, 1])
    assert (l @ g == 4*g).all()


def exclude_other(h, y, z, edges, checked):
    l = matrix(h)
    k, component = connected_components(csr_matrix(l), directed=False)
    sizes = []
    for j in range(k):
        ids = np.flatnonzero(component == j)
        m = len(ids) // 2
        assert (ids < 12).sum() == m
        block = l[np.ix_(ids, ids)]
        if matchings(block[:m, m:]) is not None:
            continue
        sizes.append(2*m)
        for block, images in local_assignments(l, y, z, edges, ids):
            if m == 6:
                key = (block.tobytes(), images.tobytes())
                if key not in checked:
                    checked[key] = exclude_twelve(block, images)
            else:
                assert m == 4
                exclude_eight(block, images)
    if 12 in sizes:
        return "twelve"
    assert sizes == [8, 8]
    assert fmpz_mat((l - 4*I).tolist()).rank() == 22
    return "eight"


def deviating_contacts(h, d, l, y, z):
    # All C images agree with D_0 off the 2-eigenspace of L.
    diff = z - y @ d
    assert not (diff @ (l - 2*I)).any()
    u, v = candidates(h, 2)
    t = v - u @ d
    a = t @ (l - 2*I)
    live = np.flatnonzero(a.any(axis=1))
    allowed = np.ones((len(live), 12, 12), dtype=bool)
    if not diff.any():
        allowed &= y[:, :12].T @ y[:, 12:] > 0
        b = t[live]
    else:
        b = a[live]
    # For the actual C permutation each iterate must sum to zero on each pair.
    for _ in range(10):
        allowed &= b[:, :12, None] == -b[:, None, 12:]
        keep = allowed.any(axis=1).all(axis=1) & allowed.any(axis=2).all(axis=1)
        live, allowed, b = live[keep], allowed[keep], b[keep] @ d
    keep = np.array([(maximum_bipartite_matching(csr_matrix(m)) >= 0).all()
                     for m in allowed], dtype=bool)
    live = live[keep]
    return u[live], v[live], a[live], allowed[keep]


def eliminate_deviations(h, d, y, z):
    l = matrix(h)
    assert (d @ d + d == l).all()
    u, v, a, allowed = deviating_contacts(h, d, l, y, z)
    labels = [u[:, j:j+12] @ (1 << np.arange(12)) for j in (0, 12)]
    minimum = None
    for i, r in enumerate(a):
        demand = r @ (12*I + 2 - l) @ r
        dots = u @ r
        j = np.flatnonzero((dots != 0) & (dots == a @ u[i]))
        for label in labels:
            j = j[(j == i) | (label[j] != label[i])]
        joint = allowed[j] & allowed[i]
        j = j[joint.any(axis=2).all(axis=1) & joint.any(axis=1).all(axis=1)]
        x, w = u[i], v[i]
        for _ in range(8):
            j = j[(v[j] @ x) == (u[j] @ w)]
            x = l @ x
            j = j[((v[j] + u[j]) @ w) == (u[j] @ x)]
            w = l @ w
        # A W row can use each unordered pair in either half at most once.
        bounds = []
        for label in labels:
            best = np.zeros(4096, dtype=np.int64)
            np.maximum.at(best, label[j], dots[j] ** 2)
            bounds.append(best.sum())
        slack = int(demand - min(bounds))
        assert slack > 0
        minimum = slack if minimum is None else min(minimum, slack)
    return len(a), minimum


def cycles(partition):
    d = np.zeros_like(I)
    basis = []
    start = 0
    for m in partition:
        n = 4*m
        for i in range(n):
            j = start+(i+1) % n
            d[start+i, j] = d[j, start+i] = 1
        step = 1 if m % 3 else 3
        for k in range(step):
            u = np.zeros(24, dtype=np.int64)
            for j in range(k, n, step):
                u[start+j] = (-1)**j
            basis.append(u)
        start += n
    # In cycle order, positions XXYY repeat.
    order = sorted(range(24), key=lambda i: i//2 % 2)
    d, u = d[np.ix_(order, order)], np.array(basis)[:, order]
    s = (u*u).sum(axis=1)
    b = (u @ d @ u.T) // s
    assert (u @ u.T == np.diag(s)).all() and (u @ d == b @ u).all()
    assert (b == b.T).all()
    return d, u, s, b


def possible_rows(s, b, i):
    # Sum of s[j] x[j]^2 + linear[j] x[j] must vanish.
    linear = 20*b[i].copy()
    linear[i] += 10
    bound = linear**2 // (4*s)
    x = np.zeros(len(s), dtype=np.int64)

    def extend(j, value):
        if j == len(s):
            if value == 0:
                yield x.copy()
            return
        remaining = bound[j+1:].sum()
        for w in range(-7, 8):
            new = value + s[j]*w*w + linear[j]*w
            if new <= remaining:
                x[j] = w
                yield from extend(j+1, new)

    return np.array(list(extend(0, 0)))


def roots(s, b):
    r = np.zeros_like(b)

    def extend(i, choices):
        if i == len(s):
            if r.diagonal() @ s == 0:
                assert not (r @ (s[:, None]*r) + 10*(b @ r + r @ b + r)).any()
                yield r.copy()
            return
        for x in choices[i]:
            r[i] = x
            rest = choices.copy()
            for j in range(i+1, len(s)):
                y = choices[j]
                y = y[y[:, i] == x[j]]
                value = y @ (s*x + 10*b[i]) + 10*(b[j] @ x + x[j])
                rest[j] = y[value == 0]
                if not len(rest[j]):
                    break
            else:
                yield from extend(i+1, rest)

    yield from extend(0, [possible_rows(s, b, i) for i in range(len(s))])


def final_check(partition):
    d, u, s, b = cycles(partition)
    e = eye(12)
    halves = np.vstack((e, [e[i]+e[j] for i, j in combinations(range(12), 2)
                             if i != j ^ 1]))
    i, j = np.where((np.arange(72)[:, None] < 12) == (np.arange(72) < 12))
    y = np.hstack((halves[i], halves[j]))
    h = (d @ d + d)[:12, 12:]
    allowed = (i >= 12) | ((halves[i] @ h * halves[j]).sum(axis=1) <= 1)
    canonical, projected = 10*(y @ d), y @ u.T
    count = Counter()
    for r in roots(s, b):
        if not r.any():
            count["zero"] += 1
            continue
        # A row with two ones on each side modulo two is impossible.
        parity = (r @ u) % 2
        if ((parity[:, :12].sum(axis=1) == 2) & (parity[:, 12:].sum(axis=1) == 2)).any():
            count["parity"] += 1
            continue
        images = projected @ r
        keep = np.flatnonzero(allowed & (images % 10 == 0).all(axis=1))
        z = canonical[keep] + images[keep] @ u
        keep = keep[((z >= 0) & (z <= 10*(2-y[keep]))).all(axis=1)]
        if len(np.unique(i[keep])) < 72 or len(np.unique(j[keep])) < 72:
            count["missing label"] += 1
            continue
        assert (halves[i[keep]].T @ halves[j[keep]] < 2-h).any()
        count["cross deficit"] += 1
    return count


def check_roots():
    for part, expected in [((3, 1, 1, 1), 628), ((3, 2, 1), 52), ((3, 3), 2320), ((6,), 1)]:
        count = final_check(part)
        print(part, dict(count), flush=True)
        assert count.total() == expected and count["zero"] == 1


def check():
    if not __debug__:
        raise RuntimeError("This proof uses assertions. Disable Python optimization.")
    for name in ("blocks", "contacts"):
        run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra",
             str(Path(__file__).resolve().with_name(name + ".cpp")), "-o", name], check=True)
    blocks = enumerate_blocks()
    checked, count, good = {}, Counter(), []
    for h in blocks:
        y, z, edges = prune(h)
        d = matchings(h)
        if not len(y):
            count["no cover"] += 1
        elif d is None:
            count[exclude_other(h, y, z, edges, checked)] += 1
        else:
            count["matchings"] += 1
            good.append((h, d, y, z))
    print("C screen:", dict(count), "scarce pairs:", dict(Counter(checked.values())), flush=True)
    assert count == {"no cover": 109, "twelve": 9, "eight": 2, "matchings": 11}
    assert Counter(checked.values()) == {12: 1, 30: 12, 42: 4, 54: 1}
    for h, d, y, z in good:
        k, comp = connected_components(csr_matrix(d), directed=False)
        parts = tuple(sorted((comp == j).sum().item()//4 for j in range(k)))
        print("cycles / 4, deviations, minimum gap:", parts,
              *eliminate_deviations(h, d, y, z), flush=True)
    check_roots()
    print("75-row completion checks passed.")


if __name__ == "__main__":
    from contextlib import chdir
    from tempfile import TemporaryDirectory

    with TemporaryDirectory() as tmp, chdir(tmp):
        check()
