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


R = 30
selected = (R >> pairs) & 1
valid = ~(np.all(selected[:, square_edge_ix], axis=2).any(axis=1))
counts = selected[valid].sum(axis=1)
L = labels[valid]
t = np.zeros((q, 2*q, 2*q, len(L)), dtype=np.int8)
indices = np.arange(len(L))
for x, y, z, w, _ in faces:
    for root, neighbor_a, neighbor_b, first, second in ((x,y,z,0,0),(y,x,w,1,0),(z,w,x,0,1),(w,z,y,1,1)):
        ta=first*q+L[:,neighbor_a]
        tb=second*q+L[:,neighbor_b]
        t[L[:,root],ta,tb,indices] += 1
        t[L[:,root],tb,ta,indices] += 1

from scipy.sparse import bmat,csr_matrix,eye
from pathlib import Path

for denom in (4,5,6):
    comp=np.array([(i,j,denom-i-j) for i in range(denom+1) for j in range(denom+1-i)])
    vw=np.array([np.r_[v,w] for v in comp for w in comp])
    dd=np.einsum('vi,vj->ijv',vw,vw)
    pairs6=np.triu_indices(6)
    D=csr_matrix(dd[pairs6[0],pairs6[1],:])
    lhs=bmat([[csr_matrix(A[:,valid]),None],
              [csr_matrix(t[:,pairs6[0],pairs6[1],:].reshape(-1,len(L))),
               -bmat([[D if i==j else None for i in range(q)] for j in range(q)],format='csr')]],format='csr')
    rhs=np.r_[b,np.zeros(q*len(pairs6[0]))]
    obj=np.r_[-counts,np.zeros(lhs.shape[1]-len(counts))]
    lp=linprog(obj,A_eq=lhs,b_eq=rhs,method='highs')
    if not lp.success: raise RuntimeError(lp.message)
    val=-lp.fun/len(edges)
    print('grid',denom,'density',val,'support',np.count_nonzero(lp.x>1e-9),flush=True)
    if val>0.5001:
        support=np.flatnonzero(lp.x>1e-9)
        np.savez('./rooted-grid-solution.npz',denom=denom,labels=L,vectors=vw,matrix=lhs[:,support].toarray(),rhs=rhs,obj=obj[support],support=support,weights=lp.x[support])
        break
