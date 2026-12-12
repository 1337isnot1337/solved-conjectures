import numpy as np
from math import comb
from scipy.optimize import linprog
from fractions import Fraction
def K(n,j,s):
    return sum((-1)**i*comb(s,i)*comb(n-s,j-i) for i in range(j+1))
n=99
for w in [list(range(36,61,4)),list(range(36,61,2)), list(range(36,60,4)),list(range(38,61,2))]:
    js=range(1,41)
    bmin={3:231,4:2079}
    # adjacent line pairs have unique 4-point supports? distinct pairs same support require square grid 4 + 2 external triangle centres, intersecting nonedges admit two pairings.
    bmin[4]=2079
    for b in [{},bmin]:
        T=np.array([[K(n,j,s)-b.get(j,0) for s in w] for j in js],float)
        l=np.array([comb(n,j)-b.get(j,0) for j in js],float)
        u=np.maximum(abs(T).max(axis=1),1.)
        r=linprog(-np.ones(len(w)),-T/u[:,None],l/u,method='highs')
        if r.success:
            print(w,b,round(1-r.fun,3),round(np.log2(1-r.fun),3))
            print([(s,round(x,3)) for s,x in zip(w,r.x) if x>0.0001],[(j,-v/u[j-1]) for j,v in zip(js,r.ineqlin.marginals) if v<0])
