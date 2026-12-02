from itertools import combinations, permutations, product
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog

q, d = 3, 3
labels = np.array(list(product(range(q), repeat=1 << d)))
edges = [(x, x | (1 << i)) for i in range(d) for x in range(1 << d) if x >> i & 1 == 0]
edge_ix = {e: k for k, e in enumerate(edges)}
faces = [(x, x | 1 << i, x | 1 << j, x | 1 << i | 1 << j, k)
         for i, j in combinations(range(d), 2)
         for k in range(d) if k not in (i, j)
         for x in range(1 << d) if (x >> i | x >> j) & 1 == 0]
square_edge_ix = [[edge_ix[(x, y)], edge_ix[(x, z)], edge_ix[(y, w)], edge_ix[(z, w)]]
                  for x, y, z, w, _ in faces]

# A(0,b,c,d) retains the lower and upper labels and forgets the order of the middle labels.
hist = np.zeros((q ** 4, len(labels)), dtype=np.int8)
for x, y, z, w, k in faces:
    a, b, c, v = labels[:, [x, y, z, w]].T
    face_type = a * q ** 3 + np.minimum(b, c) * q ** 2 + np.maximum(b, c) * q + v
    hist[face_type, np.arange(len(labels))] += 1 if x >> k & 1 == 0 else -1

nonzero = np.any(hist, axis=1)
A = np.vstack((np.ones(len(labels)), hist[nonzero])).astype(float)
b = np.zeros(len(A))
b[0] = 1
pairs = np.array([q * labels[:, x] + labels[:, y] for x, y in edges]).T

def conjugates(R):
    for perm in permutations(range(q)):
        yield sum(1 << (q * perm[a] + perm[b]) for a in range(q) for b in range(q) if R >> (q*a+b) & 1)
        yield sum(1 << (q * perm[b] + perm[a]) for a in range(q) for b in range(q) if R >> (q*a+b) & 1)

answers = []
for R in range(1 << (q*q)):
    if R != min(conjugates(R)):
        continue
    selected = (R >> pairs) & 1
    valid = ~(np.all(selected[:, square_edge_ix], axis=2).any(axis=1))
    if not valid.any():
        continue
    edge_count = selected[valid].sum(axis=1)
    x = linprog(-edge_count, A_eq=A[:,valid], b_eq=b, method='highs')
    if x.success:
        ans = Fraction(round(-x.fun, 9) / len(edges)).limit_denominator(1000)
        answers.append((R, ans))
        if ans > Fraction(1,2):
            support = [(list(map(int, S)), Fraction(float(y)).limit_denominator())
                       for S, y in zip(labels[valid], x.x) if y > 1e-7]
            # Check the primal witness in exact rational arithmetic.
            mass = [Fraction(float(y)).limit_denominator() for y in x.x]
            assert sum(mass) == 1
            for row in hist[nonzero][:,valid]:
                assert sum(int(a) * y for a, y in zip(row, mass) if y) == 0
            assert sum(int(a) * y for a, y in zip(edge_count, mass) if y)/len(edges) == ans
            print(R, ans, support)
print('Stationary feasible orbits:',len(answers),'above half:',sum(a>Fraction(1,2) for _,a in answers))
