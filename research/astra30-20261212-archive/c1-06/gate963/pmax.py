import itertools as it, math, numpy as np
def solve(A,p=None,limit=1000,orient=0):
 n=len(A);d=n.bit_length()-1
 if not p:p=max(A)
 for r in range(1,min(limit,p)):
    if math.gcd(r,p)!=1:continue
    Y=[min((r*a)%p,(-r*a)%p) for a in A];Y=sorted(t for t in Y if t);T={};s=0
    for x in Y:
       v=x&-x
       if v not in T:T[v]=x;s+=x
       if len(T)==d:
         if s<p:return True
         break
 return False
if __name__=='__main__':
 for k in range(2,7):
    n=2**k;seen=0;bad=[]
    for q in range(n,n+30):
      for a in it.combinations(range(1,q),n-1):
        if not solve(a+(q,)):
           bad.append(a+(q,))
           if len(bad)>=2:break
        seen+=1
        if seen>12000:break
      if seen>12000 or len(bad)>=2:break
    print(k,q,seen,bad,flush=True)
