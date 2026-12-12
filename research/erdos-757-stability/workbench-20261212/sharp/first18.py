from delta import *
from itertools import product
def chk(E):
 d=degree(E)
 assert 18*covers(E)[0]-5*len(d)-3*len(E)==1
 x=max(d)*2
 Z=Counter()
 for P,Q,Y in bad(E):
  for a,b in combinations(Y,2):
    if (P|Q)&(a|b):continue
    K=E+(P|x,Q|x)
    k=(F(K),twinF(K))
    Z[k]+=1
    if k==(False,False):
        print('candidate',*[label(e)for e in E],*[label(m)for m in (P,Q,a|b)])
 return Z
if __name__=='__main__':
 S=Counter()
 for t,H in list(parts())+list((str(i),A)for i,A in enumerate(TENS)):
    if len(H)==1:continue
    S[t,tuple(sorted(chk(H).items()))]+=1
    covers.cache_clear()
 print(S)
