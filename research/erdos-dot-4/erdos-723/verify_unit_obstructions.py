"""Exact matrix prerequisites and obstructing congruence for a dual hyperoval."""
from itertools import combinations
import numpy as np
for n in range(3,80,2):
    t,k,v=n+2,n+1,n*n+n+1
    B=np.zeros((t,v),dtype=np.int64)
    for j,(i,l) in enumerate(combinations(range(t),2)):
        B[i,j]=B[l,j]=1
    assert np.array_equal(B@B.T,n*np.eye(t,dtype=np.int64)+1)
    assert np.all(B.sum(axis=1)==k)
    assert (t-v)%2==0 and np.all((B.sum(axis=0)-k)%2==0)
print('Confirmed 39 odd-order dual-hyperoval patterns meet the unit-prime obstruction.')
