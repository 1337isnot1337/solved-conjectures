from cuts11 import *
for r,k in [(0,2),(0,3),(1,3),(1,4),(2,5)]:
 C=Counter();examples={}
 for L in gen(k,r):
  if not tight(L,k):continue
  W=list(evals(L,k))
  for w in W:
    mx=0
    for j,a in enumerate(w):
      if a==4:mx+=4;continue
      if a:
        cnt=[i for i,e in enumerate(L) if j in e]
        if (sum(i<3 for i in cnt)<=1 and sum(3<=i<6 for i in cnt)<=1 and len(cnt)>=3 and all(L[i].count(j)==1 for i in cnt)):
          mx+=2
    if mx>=2+7*r:
      C[mx]+=1;examples.setdefault(mx,(L,w))
 print(r,k,C,examples)
