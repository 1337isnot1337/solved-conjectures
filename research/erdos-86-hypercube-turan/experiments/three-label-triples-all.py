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


for R in range(512):
    if min(conjugates(R))!=R: continue
    selected = (R >> pairs) & 1
    valid = ~(np.all(selected[:, square_edge_ix], axis=2).any(axis=1))
    counts = selected[valid].sum(axis=1)
    L = labels[valid]
    if not len(L):
        print(R, "infeasible", flush=True)
        continue
    from scipy.sparse import bmat,csr_matrix
    from pathlib import Path
    root=Path(__file__).resolve().parent
    from itertools import combinations_with_replacement
    triples=list(combinations_with_replacement(range(6),3))
    triple_ix={u:i for i,u in enumerate(triples)}
    t=np.zeros((q,len(triples),len(L)),dtype=int)
    ix=np.arange(len(L))
    for x in range(8):
        types = np.sort(np.array([q*(x>>i&1)+L[:,x^1<<i] for i in range(3)]).T,axis=1)
        type_ix=np.array([triple_ix[tuple(u)] for u in types])
        t[L[:,x],type_ix,ix]+=1
    # Counts unordered types; multinomial multiplicity enters each independent draw column.
    for grid in (10,):
        comp=np.array([(i,j,grid-i-j) for i in range(grid+1) for j in range(grid+1-i)])
        vw=np.array([np.r_[v,w] for v in comp for w in comp])
        cols=[]
        for x,y,z in triples:
            m=1 if x==z else 3 if x==y or y==z else 6
            v = (x,y,z)
            nup = sum(j < 3 for j in v)
            num = np.ones(len(vw), dtype=int)
            for i,j in enumerate(v):
                num *= vw[:,j] - v[:i].count(j)
            den = np.prod([grid-i for i in range(nup)] + [grid-i for i in range(3-nup)])
            cols.append(m*num/den)
        D=csr_matrix(np.array(cols))
        lhs=bmat([[csr_matrix(A[:,valid]),None],[csr_matrix(t.reshape(-1,len(L))),-bmat([[D if i==j else None for i in range(q)] for j in range(q)],format='csr')]],format='csr')
        rhs=np.r_[b,np.zeros(q*len(triples))]
        obj=np.r_[-counts,np.zeros(lhs.shape[1]-len(counts))]
        lp=linprog(obj,A_eq=lhs,b_eq=rhs,method='highs')
        if not lp.success: raise RuntimeError(lp.message)
        val=-lp.fun/len(edges)
        print(R, format(val,'.10f'),np.count_nonzero(lp.x>1e-9),flush=True)
