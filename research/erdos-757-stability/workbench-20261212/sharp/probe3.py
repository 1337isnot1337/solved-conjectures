from delta import *
from collections import Counter
A=Counter()
for n,m,t,H in cases11():
    w=20*t-5*n-4*m
    if w!=3:continue
    E=tuple(sum(1<<x for x in e) for e in H)
    D=degree(E)
    if max(D.values())>3:continue
    V,P,s=shad(E)
    mask={p:s[a]|s[b] for p in P for a,b in [tuple(bits(p))] if V[a]<3 and V[b]<3}
    for p,q in combinations(mask,2):
        if p&q:continue
        I=mask[p]&mask[q]
        x=2*max(V)
        c=tuple(y for y in V if V[y]<3 and not y&(p|q) and not s[y]&I)
        J=E+(p|x,q|x)
        if c: A[len(c),F(J),twinF(J)]+=1
print(A)
