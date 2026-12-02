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
cuts=[]
for step in range(60):
    lp=linprog(-counts,A_eq=A[:,valid],b_eq=b,A_ub=np.array(cuts) if cuts else None,b_ub=np.zeros(len(cuts)) if cuts else None,method='highs')
    if not lp.success: raise RuntimeError(lp.message)
    values=np.einsum('aijm,m->aij',t,lp.x)
    new=[]
    mins=[]
    for a,M in enumerate(values):
        ev,vec=np.linalg.eigh(M)
        mins.append(ev[0])
        for j in range(2):
            if ev[j]<-1e-7:
                u=np.rint(vec[:,j]*10000).astype(np.int64)
                new.append(-np.einsum('i,j,ijm->m',u,u,t[a])/np.linalg.norm(u)**2)
    print(step,'density', round(-lp.fun/len(edges),9),'min_eigenvalue', min(mins), 'support',np.count_nonzero(lp.x>1e-7),flush=True)
    if not new:
        np.savez('./rooted30.npz',labels=L,weights=lp.x,values=values)
        break
    cuts.extend(new)
