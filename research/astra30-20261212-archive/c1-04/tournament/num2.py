from math import comb, factorial
from itertools import accumulate
def mul(p,k):
    return list(accumulate(x-y for x,y in zip(p+[0]*k,[0]*k+p)))[:-1]
def fact(a,b=0):
    p=[1]
    for i in range(2,a+1):p=mul(p,i)
    for i in range(2,b+1):p=mul(p,i)
    return p
def diff(p):
    return [x-y for x,y in zip(p+[0],[0]+p)]
def H(g,d):
    return [x-y for x,y in zip([0]*d+g,g+[0]*d)]
def get(p,i):return p[i] if 0<=i<len(p) else 0
def keys(s,exact=True):
  D=s*(s+1)//2
  tests=range((D-s+1)//2+1,D//2+1)
  h=s//2
  m=diff(fact(s))
  sums=[[0]*(h+1) for _ in tests]
  for k in range(h+1):
    g=diff(fact(k,s-k))
    L=max(diff(diff(g)))
    C=comb(s,k)
    B=factorial(k)*factorial(s-k)
    def data(u):
        cnt=[(u+k-2*i,comb(u,i)*comb(s-u,k-i)) for i in range(min(k,u)+1)]
        eta=(s*(u+k)-2*k*u+s//2)//s
        return eta,sum(c*abs(t-eta)for t,c in cnt)
    shifts=[data(u)for u in range(h+1)]
    for j,row in zip(tests,sums):
        d=D-2*j+1
        c=d*L
        if exact:c=max(diff(H(g,d)))
        for u,(e,y) in enumerate(shifts):
            loss=get(m,j-e)-get(m,j+d-e)
            row[u]+=(1+(2*k!=s))*(loss-c*y)
  q=min((v/factorial(s)/(D-2*j+1)*s**3.5,j,u) for row,j in zip(sums,tests) for u,v in enumerate(row))
  return q
if __name__=='__main__':
 for s in range(6,34):
    x=keys(s);y=keys(s,False)
    print(s,round(x[0],4),*x[1:],round(y[0],4),*y[1:],flush=True)

