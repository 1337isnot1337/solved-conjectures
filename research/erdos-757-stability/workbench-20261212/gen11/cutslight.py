from cuts11 import *
for r,k in [(0,2),(0,3),(1,3),(1,4),(2,5)]:
 C=Counter()
 for L in gen(k,r):
  if not tight(L,k):continue
  W=list(evals(L,k))
  if W:
    for w in W:
        low=sum(y==4 for y in w)
        if 4*low>=2+r*7:
            C[low]+=1; print('sample',L,w); break
 print(r,k,C)
