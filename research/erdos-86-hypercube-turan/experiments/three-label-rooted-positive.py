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

import json
from pathlib import Path

v = np.array([1,1,1,-1,-1,-1], dtype=int)
kernel = np.einsum('aijm,j->aim',t,v).reshape(-1,len(L))
constraints=np.vstack((A[:,valid],kernel)).astype(int)
targets=np.r_[b,np.zeros(len(kernel))].astype(int)
cuts=[]
cut_bounds=[]
margin=1e-5
for step in range(100):
    lp=linprog(-counts,A_eq=constraints,b_eq=targets,A_ub=np.array(cuts) if cuts else None,b_ub=np.array(cut_bounds) if cuts else None,method='highs')
    if not lp.success: raise RuntimeError(lp.message)
    values=np.einsum('aijm,m->aij',t,lp.x)
    new=[]
    mins=[]
    for a,M in enumerate(values):
        ev,vec=np.linalg.eigh(M[:-1,:-1])
        mins.append(ev[0])
        for j in range(2):
            if ev[j]<margin-1e-7:
                u=np.rint(vec[:,j]*100000).astype(np.int64)
                new.append(-np.einsum('i,j,ijm->m',u,u,t[a,:-1,:-1])/np.linalg.norm(u)**2)
    if step%5==0 or not new:
        print(step,'density', round(-lp.fun/len(edges),9),'min_eigenvalue', min(mins), 'support',np.count_nonzero(lp.x>1e-9),flush=True)
    if not new:
        break
    cuts.extend(new)
    cut_bounds.extend([-margin]*len(new))
else:
    raise RuntimeError('No numerical margin')

support = np.flatnonzero(lp.x>1e-9)
def rref(rows, width):
    pivots=[]
    active=0
    for col in range(width):
        hit=next((i for i in range(active,len(rows)) if rows[i][col]),None)
        if hit is None: continue
        rows[active],rows[hit]=rows[hit],rows[active]
        pivot=rows[active][col]
        rows[active]=[v/pivot for v in rows[active]]
        for j,row in enumerate(rows):
            if j!=active and row[col]:
                rows[j]=[x-row[col]*y for x,y in zip(row,rows[active])]
        pivots.append(col)
        active+=1
    return pivots
system=[[Fraction(int(x)) for x in row] for row in np.column_stack((constraints[:,support],targets))]
pivots=rref(system,len(support))
assert all(not row[-1] for row in system[len(pivots):])
mass=[Fraction(round(lp.x[j]*10**12),10**12) for j in support]
for i,p in enumerate(pivots):
    mass[p]=system[i][-1]-sum(system[i][j]*y for j,y in enumerate(mass) if j!=p)
assert all(y>=0 for y in mass)
assert sum(mass)==1
assert all(sum(int(a)*m for a,m in zip(row,mass))==int(b) for row,b in zip(constraints[:,support],targets))
density=sum(int(counts[i])*m for i,m in zip(support,mass))/len(edges)
assert density>Fraction(1,2)

def determinant(M):
    n=len(M)
    M=[row.copy() for row in M]
    result=Fraction(1)
    for i in range(n):
        if not M[i][i]:
            return Fraction(0)
        pivot=M[i][i]
        result*=pivot
        for j in range(i+1,n):
            scale=M[j][i]/pivot
            for k in range(i,n):
                M[j][k]-=scale*M[i][k]
    return result
for a in range(q):
    M=[[sum(int(t[a,i,j,k])*m for k,m in zip(support,mass)) for j in range(6)] for i in range(6)]
    assert all(sum(int(z)*x for z,x in zip(v,row))==0 for row in M)
    assert all(determinant([row[:dim] for row in M[:dim]])>0 for dim in range(1,6))
certificate=[[''.join(str(int(a)) for a in L[i]),str(m)] for i,m in zip(support,mass) if m]
Path('./rooted30-rational.json').write_text(json.dumps({'density':str(density),'atoms':certificate},indent=2)+'\n')
print('Exact certificate:',density,'≈',float(density),'atoms',len(certificate))
