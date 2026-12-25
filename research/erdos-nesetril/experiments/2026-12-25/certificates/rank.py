"""Integer certificates for the 49-color theorem. Run with Python 3.12.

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


def profiles(total, top=d):
    if top == 1:
        yield (total,)
        return
    for k in range(total // top + 1):
        for v in profiles(total - k * top, top - 1):
            yield v + (k,)


def groups(v):
    return v + tuple(comb(v[r-1], 2) if r == s else v[r-1] * v[s-1]
                     for r, s in PAIRS)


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
    # A strict violation implies 135 L < 71(45n - 1159).
    f = (A+cut)*(n-threshold*A)
    cap = (f.numerator-1)//f.denominator
    return Counter(surplus=n*(n-1) + cap, squares=4*cap)


def check(multipliers, fixed, paths, equal, bound, data):
    # Python integers until the final bounded matrix product.
    if any(type(v) is not int or (v < 0 and k not in equal)
           for k, v in multipliers.items()):
        raise ArithmeticError("inadmissible multiplier")

    def dot(col):
        return sum(value * multipliers[key] for key, value in col.items())

    if any(dot(col) < 0 for col in paths):
        raise ArithmeticError("negative coefficient on a free path count")
    coeff = [min(map(dot, group)) for group in fixed]
    rhs = dot(bound)
    # Every group has size at most binom(66, 2).
    if abs(rhs) + 100000 * sum(map(abs, coeff)) >= 2**62:
        raise ArithmeticError("overflow risk")
    return data @ np.array(coeff, dtype=np.int64) - rhs


def proposals(fixed, paths, equal, bound):
    # Minimize the sum of violations of inequalities, with each equality
    # split into its two directions. No solver conclusion is used as proof.
    columns = [col for group in fixed for col in group] + paths
    rows = list(dict.fromkeys(key for col in columns for key in col))
    index = {key: i for i, key in enumerate(rows)}
    pos, val = [], []
    j = 0
    for i, group in enumerate(fixed):
        for _ in group:
            pos.append((len(rows)+i, j))
            val.append(1)
            j += 1
    for j, col in enumerate(columns):
        for key, value in col.items():
            pos.append((index[key], j))
            val.append(value)
    shape = len(rows)+len(fixed), len(columns)
    matrix = coo_matrix((val, tuple(zip(*pos))), shape=shape).tocsr()
    reverse = [index[key] for key in rows if key in equal]
    reverse.extend(range(len(rows), shape[0]))
    matrix = vstack((matrix, -matrix[reverse]))
    size = matrix.shape[0]
    matrix = hstack((matrix, -eye(size))).tocsr()
    objective = np.r_[np.zeros(shape[1]), np.ones(size)]

    def propose(group_counts):
        rhs = np.r_[[bound[k] for k in rows], group_counts]
        result = linprog(objective, matrix, np.r_[rhs, -rhs[reverse]],
                         method="highs")
        if not result.success:
            raise RuntimeError(result.message)
        prices = -result.ineqlin.marginals
        prices[reverse] -= prices[shape[0]:]
        m = Counter({k: round(float(prices[i]) * 10**7)
                     for i, k in enumerate(rows)})
        for r in D:
            m['wedge', r] = max(m['wedge', r], max(
                sum(m['tangent', r, s, h] for h in range(1, s)) for s in D))
        return m

    return propose



def relax(n, size=None):
    fixed, paths, equal = constraints()
    bound=bounds(n)
    bound['total']=2*n; equal.add('total')
    if size:
        bound['size']=size;equal.add('size')
    for r in D:
        u=fixed[r-1][0]
        u['total']=r
        if size:u['size']=1
        u['sum',r]=r-2*n;equal.add(('sum',r))
        if size:
            u['deg',r]=1-size;equal.add(('deg',r))
    for (r,s),group in zip(PAIRS,fixed[d:]):
        for u in group:
            u['sum',r]+=s;u['sum',s]+=r
            if size:
                u['deg',r]+=1;u['deg',s]+=1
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
    mat = vstack((matrix, -matrix[reverse])).tocsr()
    rhs=np.array([bound[k] for k in rows])
    rhs=np.r_[rhs,-rhs[reverse]]
    for it in range(50):
        big=hstack((mat,-eye(mat.shape[0]))).tocsr()
        opt=linprog(np.r_[np.zeros(len(columns)),np.ones(mat.shape[0])],big,rhs,method='highs',options={'threads':1})
        if not opt.success:print('failure',opt.message,flush=True);return
        if opt.fun>1e-6:
            print('OK',d,K,n,size,it,opt.fun,flush=True);return
        hist=opt.x[:d]
        Y=np.diag(hist)
        j=d
        for (r,s),group in zip(PAIRS,fixed[d:]):
            q=opt.x[j:j+len(group)].sum();j+=len(group)
            Y[r-1,s-1]+=q;Y[s-1,r-1]+=q
        val,U=np.linalg.eigh(Y)
        if val[0]>-1e-5:
            print('FAILED',d,K,n,size,it,hist.round(2),flush=True);return
        for lam,u in zip(val,U.T):
            if lam>=-1e-5:break
            h=np.rint(u*1000).astype(np.int64)
            e=list(-h*h)
            for (r,s),group in zip(PAIRS,fixed[d:]):
                e.extend([-2*h[r-1]*h[s-1]]*len(group))
            e.extend([0]*len(paths))
            mat=vstack((mat,coo_matrix([e])/1.e6)).tocsr()
            rhs=np.r_[rhs,0]
    print('STALLED',n,size,val[0],flush=True)
for n in map(int,sys.argv[3:]):
    relax(n)
