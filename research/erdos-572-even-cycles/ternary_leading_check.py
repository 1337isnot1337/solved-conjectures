"""Characteristic three, corroboration for all-three.md.

Usage: python3 ternary_leading_check.py M PART PARTS, for q=3^M. Needs numpy and
leading_pairs_check.py beside it. For each point exponent N with top digit two, at
least two digits two and digit sum at most M+1, the script looks for a cyclic order of
the digits in which no exponent D between L and q-1 passes the first path family at
all admissible totals. It fails if some N has no such order.
"""
import sys,time,numpy as np
from leading_pairs_check import binom_table,I_closed
m,part,parts=map(int,sys.argv[1:]);p=3;q=3**m;L=(q-1)//2;t0=time.time()
B=binom_table(p,q);I=I_closed(p,m,B)
dg=lambda n:[n//3**i%3 for i in range(m)]
rot=lambda x:(x*3-1)%(q-1)+1 if x else 0      # cyclic digit shift, q-1 fixed
Ns=[N for N in range(q) if dg(N)[-1]==2 and dg(N).count(2)>=2 and sum(dg(N))<=m+1][part::parts]
Ds=np.arange(L+1,q-1)
G={}
for H in range(2,q,2):
    r=np.arange(1,H);g=B[Ds][:,r]*B[Ds][:,H-r]%p;g[2*Ds-H>q-1]=0
    G[H]=g
def test(N,k):
    alive=np.ones(len(Ds),bool)
    for K in sorted(range(max(2,2*N-q+1),min(q-1,2*N)+1),key=lambda K:np.count_nonzero(B[N,1:K]*B[N,K-1:0:-1]%p) or q):
        j=np.arange(1,K);w=B[N,j]*B[N,K-j]%p;j=j[w!=0];w=w[w!=0]
        if not len(j):continue
        a=j.copy();b=K-j;c=K
        for _ in range(k):a=np.array([rot(x) for x in a]);b=np.array([rot(x) for x in b]);c=rot(c)
        W=int(w.sum())
        for H in range(2,q,2):
            h=H//2;r=np.arange(1,H);l=H-r;ev=r%2==0
            v=W*(int(I[0,L-h])+int(I[c,L+h])+int(I[c,L-h]))-int(w@(I[a,L-h]+I[b,L-h]))
            v=v+w@I[a][:,L+r-h]+w@I[b][:,L+l-h]-W*(I[c,L+r-h]+I[c,L+l-h])
            e=r[ev]//2;f=l[ev]//2;z=np.zeros(H-1,dtype=np.int64)
            Za=(I[0,L-e]+I[a][:,L+e]-I[a][:,L-e])%p;Zb=(I[0,L-f]+I[b][:,L+f]-I[b][:,L-f])%p
            z[ev]=w@(Za*Zb%p)
            alive&=(G[H]@((v+z)%p))%p==0
            if not alive.any():return 0
    return int(alive.sum())
bad=[]
for N in Ns:
    for k in range(m):
        if test(N,k)==0:break
    else:bad.append(''.join(map(str,dg(N)[::-1])))
print(f'q=3^{m} part {part}/{parts}: eligible N {len(Ns)}, with no contradictory rotation: {bad} t={time.time()-t0:.1f}')
assert not bad
