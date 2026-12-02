from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import lcm
from pathlib import Path
import json

import numpy as np
from scipy.linalg import qr

base=Path(__file__).resolve().parent
z=np.load(base/'triple-dual-matrix.npz')
A,b,w=z['A'],z['b'],z['dual']
support=np.flatnonzero(abs(w)>1e-8)
active=np.flatnonzero(abs(A@w-b)<1e-3)
_,R,rows=qr(A[active][:,support].T,mode='economic',pivoting=True)
assert np.min(abs(R.diagonal()))>1e-3
chosen=active[rows[:len(support)]]
B=np.column_stack((A[chosen][:,support],b[chosen])).astype(object).tolist()
n=len(B)
prev=1
for i in range(n-1):
    p=next(j for j in range(i,n) if B[j][i])
    B[i],B[p]=B[p],B[i]
    pivot=B[i][i]
    for j in range(i+1,n):
        for k in range(i+1,n+1):
            num=B[j][k]*pivot-B[j][i]*B[i][k]
            assert num%prev==0
            B[j][k]=num//prev
        B[j][i]=0
    prev=pivot
solution=[F(0)]*n
for i in reversed(range(n)):
    solution[i]=(F(B[i][-1])-sum(B[i][j]*solution[j] for j in range(i+1,n)))/B[i][i]
D=lcm(*(x.denominator for x in solution))
W=[0]*len(w)
for i,y in zip(support,solution):
    W[i]=int(y*D)
assert W[0]==6*D
minimum=min(sum(int(a)*W[j] for j,a in enumerate(row) if a and W[j])-int(k)*D for row,k in zip(A,b))
assert minimum>=0,minimum
print('Exact dual feasible, denominator',D)

face_types=[(a,h,j,c) for a,h,j,c in product(range(3),repeat=4) if h<=j]
triples=list(combinations_with_replacement(range(6),3))
out={'population':10,'scale':D,'edge_bound':W[0],'face_balance':[[list(f),w] for f,w in zip(face_types,W[1:55]) if w], 'rooted_triples':[[[list(t),v] for t,v in zip(triples,W[55+a*56:55+(a+1)*56]) if v] for a in range(3)]}
(base/'rooted-triple-dual.json').write_text(json.dumps(out,indent=2)+'\n')
