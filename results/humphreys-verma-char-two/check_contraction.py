"""A certificate for the F4 lifting calculation in characteristic two.

Run with Python 3.10 or later, with assertions enabled, in the same
directory as check_short.py. The four constants at the end are the
coefficients of the maps in the ordered bases defined by basis(nu).
"""

from collections import defaultdict
from functools import cache
from itertools import product

import check_short as sc
from check_short import (bits, xor, apply, rank, independent, add, zero, theta, xi,
                         ad, dual, awt, pairs, wedge, root_action)

tau = (2, 0, 0, 0)
positive = [i for i, w in enumerate(awt) if w > zero]
negative = [dual[i] for i in positive]
alphas = [(1, -1, -1, -1), (0, 0, 0, 2), (0, 0, 1, -1), (0, 1, -1, 0)]


def bar(i):
    return dual[i] if i < 24 else i


def duals(v):
    return xor(1 << (246 * dual[i] + (x ^ 1))
               for j in bits(v) for i, x in [divmod(j, 246)])


def weight_subset(w):
    return tuple(-a for a in w)


def xor_sets(vectors):
    result = set()
    for u in vectors:
        result.symmetric_difference_update(u)
    return result


def span_check(v, columns):
    piv = {}
    for x in columns:
        while x:
            k = x.bit_length() - 1
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    while v:
        k = v.bit_length() - 1
        if k not in piv:
            return False
        v ^= piv[k]
    return True


def through(l, r, nr):
    left = defaultdict(list)
    for i, a, x in l:
        left[dual[a], x ^ 1].append(i)
    return xor(1 << (i * nr + j) for j, b, y in r for i in left[b, y])


def lift_action():
    d = [[wedge(op[i], 1 << j) ^ wedge(1 << i, op[j]) for i, j in pairs]
         for op in ad]
    orbit = []

    def candidates():
        yield wedge(1 << awt.index(theta), 1 << awt.index((1, 0, 1, 0)))
        for v in orbit:
            for m in d:
                yield apply(m, v)

    for v in independent(candidates()):
        orbit.append(v)
    reps, pr = sc.symplectic_quotient(orbit)
    assert len(reps) == 246
    assert all([apply(pr, apply(t, v)) for v in reps] == m
               for t, m in zip(d, matrices))

    def exterior(entry):
        rows = []
        for degree in range(2 * len(entry) - 1):
            m = [xor(wedge(r[i], entry[degree - k][j])
                     for k, r in enumerate(entry) if 0 <= degree - k < len(entry))
                 for i, j in pairs]
            t = [apply(pr, apply(m, v)) for v in reps]
            assert rank(orbit + [apply(m, v) for v in orbit]) == len(orbit)
            assert all(apply(pr, apply(m, v)) == apply(t, apply(pr, v)) for v in orbit)
            rows.append(t)
        return rows

    opp = exterior([[1 << bar(i) for i in range(26)]])[0]
    assert all(apply(opp, v) == 1 << i for i, v in enumerate(opp))
    roots = []
    identity = [1 << i for i in range(26)]
    for a in alphas:
        if a in awt:
            i = awt.index(a)
            coeff = [identity, ad[i], [1 << i if j == dual[i] else 0 for j in range(26)]]
            step = 2
        else:
            coeff = [identity, [1 << awt.index(add(w, a)) if add(w, a) in awt else 0
                                for w in awt]]
            step = 1
        roots.append((coeff, exterior(coeff), step))
    return opp, roots


def raise_by_simple(v, r):
    a, x, step = r
    outputs = defaultdict(set)
    for j, k, l in product(range(len(a)), range(len(a)), range(len(x))):
        degree = j + k + l
        if degree == 0 or degree % step:
            continue
        for i, b, u in v:
            if a[j][i] and a[k][b] and x[l][u]:
                outputs[degree].symmetric_difference_update(
                    product(bits(a[j][i]), bits(a[k][b]), bits(x[l][u])))
    return {i: z for i, z in outputs.items() if z}


def shift_two(d, v):
    result = 0
    for j in bits(v):
        a, x = divmod(j, 246)
        result ^= xor(1 << (246 * i + x) for i in bits(ad[d][a]))
        result ^= matrices[d][x] << (246 * a)
    return result


def opp_two(v):
    return xor(opposition[x] << (246 * bar(a))
               for j in bits(v) for a, x in [divmod(j, 246)])


def pbw_matrix():
    # Index by the subset acting on the *other* tensor factors.
    rows = [1 << (246 * dual[top_a] + (top_x ^ 1))]
    for d in positive:
        rows.extend([shift_two(d, v) for v in rows])
    rows.reverse()
    assert len(rows) == rank(rows) == 4096 and rows[0] == 1 << (top_a * 246 + top_x)
    inv = defaultdict(int)
    for j, v in enumerate(rows):
        assert apply(p, v) == v
        for k in bits(v):
            inv[k] ^= 1 << j
    gram = [xor(inv[k] for k in bits(duals(opp_two(v)))) for v in rows]
    assert rank(gram) == 4096
    assert all((gram[j] >> i) & 1 for i, r in enumerate(gram) for j in bits(r))
    return rows, gram


def mixed_terms(eta):
    # Coefficients of the first tensor slot paired with the bottom map.
    low = sc.combination(a_maps[2], eta)
    return [(k, xor(1 << i for i, a, x in low if (row >> (dual[a] * 246 + (x ^ 1))) & 1))
            for k, row in enumerate(pbw)]


def act_subset(mask, v):
    for k in bits(mask):
        v = root_action(positive[k], ad, v, matrices)
    return v


def all_subsets(v):
    words = [v]
    for d in positive:
        words.extend([root_action(d, ad, w, matrices) if w else set() for w in words])
    return words


def mixed_value(v, terms):
    return xor(1 << (246 * i + x) for k, h in terms if h
               for i, a, x in act_subset(k, v) if (h >> dual[a]) & 1)


def socle_value(v):
    # Pair the input A against the top vector of the copy S in X tensor A.
    z = {(top_x, a, x) for i, a, x in v if i == dual[top_a]}
    for d in negative:
        z = root_action(d, matrices, z, matrices)
    r = xor(1 << i for i, a, x in z if (a, x) == (dual[top_a], top_x ^ 1))
    assert bool(r) == bool(z)
    return r


def gram_value(left, right):
    match = 0
    for i, a in enumerate(left):
        if not a:
            continue
        rhs = xor_sets(right[j] for j in bits(gram[i]))
        pool = defaultdict(int)
        for j, b, y in rhs:
            pool[dual[b], y ^ 1] ^= 1 << j
        for u, b, y in a:
            c = xor(pool[bar(b), j] for j in bits(opposition[y]))
            match ^= c << (26 * bar(u))
    return match


@cache
def basis(nu):
    pool = defaultdict(list)
    for j, w in enumerate(weights):
        pool[w].append(j)
    v = [(i, a, x) for i, w in enumerate(awt) for a, u in enumerate(awt)
         for x in pool[add(nu, weight_subset(add(w, u)))]]
    return v, {p: k for k, p in enumerate(v)}


def from_integer(nu, v):
    ts, _ = basis(nu)
    assert 0 < v < (1 << len(ts))
    return {ts[i] for i in bits(v)}


def verify_projection(v):
    cols = defaultdict(int)
    for i, a, x in v:
        cols[i] ^= 1 << (246 * a + x)
    assert all(apply(p, u) == u for u in cols.values())


def natural(coords, nu):
    indices = [i for i, w in enumerate(weights) if w == nu]
    return xor_sets({(dual[j], *divmod(k, 246)) for j in range(26)
                     for k in bits(p[246 * j + indices[c]])} for c in bits(coords))


def setup():
    global matrices, weights, p, top_a, top_x, opposition, roots, pbw, gram, a_maps
    matrices, weights = sc.exterior_model()
    p = sc.projection(matrices)
    top_a, top_x = awt.index(theta), weights.index(xi)
    opposition, roots = lift_action()
    pbw, gram = pbw_matrix()
    a_maps = sc.endpoints("A", zero, matrices, weights, p)
    print("PBW Gram entries", sum(x.bit_count() for x in gram))


def calibration():
    setup()
    for nu in [tau, zero]:
        b = sc.endpoints("X", nu, matrices, weights, p)
        for c in range(len(b[0])):
            y = natural(1 << c, nu)
            verify_projection(y)
            ids = [i for i, w in enumerate(weights) if w == nu]
            assert socle_value(y) == xor(1 << ids[i] for i in bits(b[0][c]))
            for eta in [2, 3]:
                expected = sc.mixed(sc.combination(a_maps[2], eta), b[1][c], p)
                assert mixed_value(y, mixed_terms(eta)) == expected
            if nu == tau:
                assert all(not raise_by_simple(y, r) for r in roots)
                words = all_subsets(y)
                assert not gram_value(words, words)
        print("Natural maps at", nu, "match the socle and mixed formulas")


def check_pair(e, f, left, right):
    # Left is constrained by e on the right, and conversely.
    maps = {nu: sc.endpoints("X", nu, matrices, weights, p) for nu in (tau, zero)}
    tables = []
    for eta, cs in ((e, left), (f, right)):
        assert apply(a_maps[0], eta)
        tab = []
        for nu, c in zip((tau, zero), cs):
            y = from_integer(nu, c)
            verify_projection(y)
            assert all(not raise_by_simple(y, r) for r in roots)
            assert socle_value(y)
            vals = [through(u, v, 246) for u in a_maps[1] for v in maps[nu][2]]
            mixed = mixed_value(y, mixed_terms(eta))
            assert span_check(mixed, vals)
            tab.append(all_subsets(y))
            print("Verified parameter", eta, nu, len(y), "mixed entries", mixed.bit_count())
        tables.append(tab)
    for i, j in product(range(2), repeat=2):
        z = gram_value(tables[0][i], tables[1][j])
        assert z == 0
        print("Pairing zero", i, j)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    calibration()
    # In each pair the first vector has weight tau, the second weight zero.
    left = [
        0xd004400000000000000000000000284069a180e400001400400140f158000a002000563c5600000000100440000048b000080880018010000010200000040001988331aa2804,
        0x36018280360000000f3061201980000002a884231a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000008020c12aa69000004010604a21a4001100160a0d80100000000017804669400110500000200001040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    ]
    right = [
        0xd004400000000000000000000000000069a180e40000000000000000000000000000000000000000000000000000000000000000000010000010200000040000000000000000,
        0x16310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080280068000000004012001a000000000442200c80000400000000000000000000021110e00040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    ]
    check_pair(3, 3, left, right)


if __name__ == "__main__":
    main()
