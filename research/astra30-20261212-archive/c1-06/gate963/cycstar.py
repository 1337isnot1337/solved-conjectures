import math,itertools
def one(A,M,b):
 x=0;k=[]
 for y in sorted(min((a*b)%M,(-a*b)%M) for a in A):
    if y>x:x+=y;k.append(y)
 return k
def good(A,M,all=False):
  k=len(A).bit_length()
  return any(len(one(A,M,b))>=k for b in range(1,1+M//2) if all or math.gcd(b,M)==1)
for units in [True,False]:
 for k in range(1,7):
    n=2**k;f=False
    for q in range(n,n+20):
      M=2*q+1
      for A in itertools.combinations(range(1,q+1),n):
        if not good(A,M,not units):
            print(units,k,M,'bad',A,flush=True);f=True;break
      if f or q>=n+5:break
    if not f:print(units,k,M,'ok',flush=True)
