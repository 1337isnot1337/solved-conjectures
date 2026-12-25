"""Integer certificates for the 49-color theorem. Run with Python 3.12.

SciPy proposes multipliers. Only the integer check eliminates profiles.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack, vstack

D = range(1, 7)
PAIRS = list(combinations_with_replacement(D, 2))


def profiles(total, top=6):
    if top == 1:
        yield (total,)
        return
    for k in range(total // top + 1):
        for v in profiles(total - k * top, top - 1):
            yield v + (k,)


def groups(v):
    return v + tuple(comb(v[r-1], 2) if r == s else v[r-1] * v[s-1]
                     for r, s in PAIRS)


def pair_types(r, s, d, cut):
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
                if c + max(p, t) + adj > d or (red and c*d > cut):
                    continue
                yield adj, red, a, b, z, c


def constraints(d=6, cut=11):
    degrees = range(1, d+1)
    classes = list(combinations_with_replacement(degrees, 2))
    # If several triangles are possible on a red edge, count in half
    # units to allow for repeated opposite edges in four-cycles.
    factor = 1 if cut//d == 1 else 2
    triangle = factor*d - (cut//d - 1)*factor//2
    # Each column describes one vertex, one pair, or a two-path count.
    vertices = {r: Counter() for r in degrees}
    pairs = {(r, s): [] for r, s in classes}
    paths = {}
    for r, v in vertices.items():
        v['red', r] = -r
        v['blue', r] = r - d
        v['a', r] = -(d-1)*r
        v['b', r] = v['z', r] = r
        v['common', r] = -d*(d-1)
        v['cost', r] = -factor*cut*r
        v['surplus'] = -r*r
    for r, s in product(degrees, repeat=2):
        w = paths[r, s] = Counter()
        w['wedge', r] = 1
        for h in range(1, s):
            w['tangent', r, s, h] = -1
            vertices[s]['tangent', r, s, h] = -comb(h+1, 2)
    for r, s in classes:
        for adj, red, a, b, z, c in pair_types(r, s, d, cut):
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
                cost = x * (factor*(c-1) + triangle*adj)
                u['cost', i] += cost
                u['squares'] += cost
                u['surplus'] += adj*i*j
                if red:
                    for h in range(1, j):
                        u['tangent', i, j, h] += h
                if not adj:
                    for h in range((i+1)//2):
                        u['cover', i, h] += (j-y)*(int(x <= h) - int(x >= i-h))
    fixed = [[vertices[r]] for r in degrees] + [pairs[k] for k in classes]
    equal = {(key, r) for key in ('red', 'b', 'z') for r in degrees}
    return fixed, list(paths.values()), equal


def bounds(n):
    # A strict violation implies 135 L < 71(45n - 1159).
    cap = (71*(45*n - 1159) - 1) // 135
    return Counter(surplus=n*(n-1) + cap, squares=2*cap)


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
    if abs(rhs) + 2145 * sum(map(abs, coeff)) >= 2**62:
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


def main():
    fixed, paths, equal = constraints()
    for n in range(26, 34):
        data = np.array([groups(v) for v in profiles(2*n)
                         if comb(sum(v), 2) >= n], dtype=np.int64)
        bound = bounds(n)
        propose = proposals(fixed, paths, equal, bound)
        # For each histogram keep the largest certified contradiction.
        best = np.full(len(data), -(2**62), dtype=np.int64)
        steps = 0
        while best.min() <= 0:
            i = best.argmin()
            m = propose(data[i])
            gap = check(m, fixed, paths, equal, bound, data)
            if gap[i] <= 0:
                raise RuntimeError(f"unresolved histogram at {n}: {data[i, :6]}")
            best = np.maximum(best, gap)
            steps += 1
        print(f"{n} edges: {len(data)} histograms, {steps} certificates",
              flush=True)
    print("All histograms excluded by integer checks.")


if __name__ == "__main__":
    main()
