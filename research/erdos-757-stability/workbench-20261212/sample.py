from stats import *
for i,(n,t,H,I,K,A,C) in enumerate(L):
 if A or any(len(k)>1 for k in K): continue
 m=len(H);D=frozenset().union(*K);wd=de(D)
 for P in match(C):
    bad=[x for x in I if sum(y in wd or y in P for e in H if x in e for y in e)>4]
    if not bad:continue
    p=3*n+2*m-11*t
    z=len(set(de(H))-set(wd)-set(I)-set(de(C)))
    print('case',n,m,t,p,'Z',z,'R',len(D),len(C),'bad',bad)
    print('I',I,'D',show(D),'C',show(C),'stars',show(H-C-D))
    if i>9500:break
