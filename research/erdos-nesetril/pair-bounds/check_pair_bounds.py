"""Certify finite strong edge coloring bounds through integer combinations."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, comb, floor

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack, vstack

from check_degree_six import constraints, pair_types


def certify(d, cut, n, cap, lo, hi):
    degrees = range(1, d+1)
    classes = list(combinations_with_replacement(degrees, 2))
    fixed, auxiliary, equal = constraints(d, cut)
    bound = Counter(surplus=n*(n-1) + cap, squares=4*cap)
    bound['total'] = 2*n
    equal.add('total')
    bound['size_lo'] = -lo
    bound['size_hi'] = hi
    # The last d auxiliary variables count losses at each endpoint degree.
    bound["lmax"] = 2*cap
    for r in degrees:
        u = fixed[r-1][0]
        u['total'] = r
        u['extra', r] = r*(n-1)
        u['top', r] = -r*(n-1)
        u['cost', r] = 0
        u['lim', r] = -r*cut
        loss = Counter()
        loss['top', r] = -1
        loss['cost', r] = -2
        loss['lim', r] = 1
        loss['lmax'] = 1
        auxiliary.append(loss)
        u['size_hi'] = 1
        u['size_lo'] = -1
        u['sum', r] = r-2*n
        equal.add(('sum', r))
        u['hi', r] = 1-hi
        u['lo', r] = lo-1
    for (r, s), group in zip(classes, fixed[d:]):
        for u in group:
            for i, k in ((r, s), (s, r)):
                u['sum', i] += k
                u['hi', i] += 1
                u['lo', i] -= 1
    for (r, s), group in zip(classes, fixed[d:]):
        types = pair_types(r, s, d, cut)
        for u, (adj, red, a, b, _, _) in zip(group, types, strict=True):
            for i, j, x in ((r, s, a), (s, r, b)):
                h = (i*adj-red+x)*j
                u['extra', i] -= h
                u['top', i] += h
    columns = [col for group in fixed for col in group] + auxiliary
    rows = list(dict.fromkeys(key for col in columns for key in col))
    index = {key: i for i, key in enumerate(rows)}
    pos, val = [], []
    for j, col in enumerate(columns):
        for key, value in col.items():
            pos.append((index[key], j))
            val.append(value)
    shape = len(rows), len(columns)
    matrix = coo_matrix((val, tuple(zip(*pos))), shape=shape).tocsr()
    reverse = [index[key] for key in rows if key in equal]
    matrix = vstack((matrix, -matrix[reverse])).tocsr()
    rhs = np.array([bound[k] for k in rows])
    rhs = np.r_[rhs, -rhs[reverse]]
    big = hstack((matrix, -eye(matrix.shape[0]))).tocsr()
    opt = linprog(np.r_[np.zeros(len(columns)), np.ones(matrix.shape[0])],
                  big, rhs, method="highs")
    if not opt.success:
        raise RuntimeError(opt.message)
    prices = -opt.ineqlin.marginals
    prices[reverse] -= prices[shape[0]:]
    mult = Counter({k: round(float(prices[i]) * 10**10)
                    for i, k in enumerate(rows)})
    if any(type(v) is not int or (v < 0 and k not in equal)
           for k, v in mult.items()):
        raise ArithmeticError("bad price")

    def dot(col):
        return sum(mult[key] * value for key, value in col.items())

    # Bound every negative rounding residual by the total number of
    # vertices, pairs or auxiliary counts (paths and losses). All sums here use Python int.
    start = len(columns)-len(auxiliary)
    lower = sum(limit * min(0, min(map(dot, block))) for limit, block in [
        (2*n, columns[:d]), (comb(2*n, 2), columns[d:start]),
        ((d-1)*n + 2*cap, auxiliary)])
    if lower > dot(bound):
        return 1
    if lo == hi:
        raise ArithmeticError(f"no certificate for degree {d}, n={n}, size={lo}")
    mid = (lo+hi)//2
    return (certify(d, cut, n, cap, lo, mid)
            + certify(d, cut, n, cap, mid+1, hi))


def verify(d, k):
    delta = 2*d*(d-1)
    cut = delta-k
    if cut//d < 2:
        raise ValueError("helper must use doubled loss units")
    a = 3*k//2 - Fraction(1, 3) - delta
    b = Fraction(d*d, 2) + 2*d - 1
    target = 2 + Fraction(2*(k % 2), delta)
    if not 0 < a < b:
        raise ValueError("invalid chord")
    first = floor(a*target) + 1
    last = ceil((b*(b+cut) - target*a*(a+cut))/(b-a)) - 1
    for n in range(first, last+1):
        cap = ceil((a+cut)*(n-target*a)) - 1
        count = certify(d, cut, n, cap, (2*n+d-1)//d, 2*n)
        print(d, k, n, cap, count, flush=True)


if __name__ == "__main__":
    for degree, palette in ((7, 68), (8, 90), (9, 115), (10, 142), (11, 173),
                            (12, 207), (13, 244), (14, 284), (15, 326)):
        verify(degree, palette)
