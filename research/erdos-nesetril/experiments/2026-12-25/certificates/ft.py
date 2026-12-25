"""Check strong coloring bounds by integer combinations of pair counts.

SciPy proposes multipliers. Only the integer check eliminates profiles.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack, vstack

from fractions import Fraction as F
import sys
d, K = map(int, sys.argv[1:3])
N = 2*d*(d-1)
A = (3*K//2) - F(1,3) - N
B = F(d*d,2) + 2*d-1
cut = N-K
threshold = 2+F(2*(K%2),N)
tmax = cut//d
D = range(1, d+1)
PAIRS = list(combinations_with_replacement(D, 2))


def pair_types(r, s):
    # j = 0 nonadjacent, 1 blue, 2 red. c only counts common
    # neighbors reached by at least one red edge.
    for j in range(3):
        red, adj = int(j == 2), int(j != 0)
        for a, b in product(range(r + 1 - red), range(s + 1 - red)):
            if r == s and a > b:
                continue
            p, t = r - red - a, s - red - b
            if not adj and p*t and (
                    max(p, t) >= d or max((p-1)*t, (t-1)*p) > cut):
                continue
            for z in range(min(a, b) + 1):
                c = a + b - z
                if c + max(p, t) + adj > d or (red and c > tmax):
                    continue
                yield adj, red, a, b, z, c


def constraints():
    # Each column describes one vertex, one pair, or a two-path count.
    vertices = {r: Counter() for r in D}
    pairs = {(r, s): [] for r, s in PAIRS}
    paths = {}
    for r, v in vertices.items():
        v['red', r] = -r
        v['blue', r] = r - d
        v['a', r] = -(d-1)*r
        v['b', r] = v['z', r] = r
        v['common', r] = -d*(d-1)
        v['cost', r] = -2*cut*r
        v['surplus'] = -r*r
    for r, s in product(D, repeat=2):
        w = paths[r, s] = Counter()
        w['wedge', r] = 1
        for h in range(1, s):
            w['tangent', r, s, h] = -1
            vertices[s]['tangent', r, s, h] = -comb(h+1, 2)
    for r, s in PAIRS:
        for adj, red, a, b, z, c in pair_types(r, s):
            u = Counter()
            pairs[r, s].append(u)
            if r == s:
                u['wedge', r] = -z
            for i, j, x, y in ((r, s, a, b), (s, r, b, a)):
                u['red', i] += red
                u['blue', i] += adj - red
                u['a', i] += x
                u['b', i] += y - adj*j
                u['z', i] += z - red*j
                u['common', i] += c
                cost = x * (2*(c-1) + (2*d-tmax+1)*adj)
                u['cost', i] += cost
                u['squares'] += cost
                u['surplus'] += adj*i*j
                if red:
                    for h in range(1, j):
                        u['tangent', i, j, h] += h
                if not adj:
                    for h in range((i+1)//2):
                        u['cover', i, h] += (j-y)*(int(x <= h) - int(x >= i-h))
    fixed = [[vertices[r]] for r in D] + [pairs[k] for k in PAIRS]
    equal = {(key, r) for key in ('red', 'b', 'z') for r in D}
    return fixed, list(paths.values()), equal


def bounds(n):
    f = (A+cut)*(n-threshold*A)
    cap = (f.numerator-1)//f.denominator
    return Counter(surplus=n*(n-1) + cap, squares=4*cap)



def relax(n, lo, hi):
    fixed, paths, equal = constraints()
    bound = bounds(n)
    bound['total'] = 2*n
    equal.add('total')
    bound['size_lo'] = -lo
    bound['size_hi'] = hi
    for r in D:
        u = fixed[r-1][0]
        u['total'] = r
        u['size_hi'] = 1
        u['size_lo'] = -1
        u['sum', r] = r-2*n
        equal.add(('sum', r))
        u['hi', r] = 1-hi
        u['lo', r] = lo-1
    for (r, s), group in zip(PAIRS, fixed[d:]):
        for u in group:
            for i, k in ((r, s), (s, r)):
                u['sum', i] += k
                u['hi', i] += 1
                u['lo', i] -= 1
    columns = [col for group in fixed for col in group] + paths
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
                  big, rhs, method="highs", options={'threads': 1})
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

    start = len(columns)-len(paths)
    lower = sum(limit * min(0, min(map(dot, block))) for limit, block in [
        (2*n, columns[:d]), (comb(2*n, 2), columns[d:start]),
        ((d-1)*n, paths)])
    if lower > dot(bound):
        return 1
    if lo == hi:
        print('Bad', n, lo, opt.x[:d].round(2), flush=True)
        return 0
    mid = (lo+hi)//2
    return relax(n, lo, mid)+relax(n, mid+1, hi)


start = int(A*threshold)+1
end = (B*(B+cut)-threshold*A*(A+cut))/(B-A)
last = (end.numerator-1)//end.denominator
for n in ([int(z) for z in sys.argv[3:]] or range(start, last+1)):
    print(d, K, n, relax(n, (2*n+d-1)//d, 2*n), flush=True)
