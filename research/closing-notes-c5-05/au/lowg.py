import numpy as n
import mpmath as mp
mp.mp.dps=60
def ker(m,u,v,x):
 def f(a): return mp.expm1(m*a)/mp.expm1(a) if a else m
 if u==v: slope=mp.diff(f,u)*mp.exp(-m*u)/m
 else:slope=(f(u)-f(v))/(mp.exp(m*u)-mp.exp(m*v))
 return f(u)+slope*(mp.exp(m*x)-mp.exp(m*u))-f(x)
def test(r,M=8,h=.4,x=-.1):
 a=[mp.mpf(h)*(i-M/2) for i in range(M)]
 r=mp.mpf(r);x=mp.mpf(x)
 K=mp.matrix([[ker(r,u,v,x)for u in a]for v in a])
 J=mp.matrix([[mp.exp(x/2)*ker(r-1,u,v,x)for u in a] for v in a])
 L=mp.inverse(mp.cholesky(K))
 e=mp.eigsy(L*J*L.T,eigvals_only=True)
 return [float(min(e)),float(max(e))]
def test1(r,M=8,h=.4,x=-.12):
 a=[mp.mpf(h)*(i-M/2) for i in range(M)]
 r=mp.mpf(r);x=mp.mpf(x)
 K=mp.matrix([[ker(r,u,v,x)for u in a]for v in a])
 J=mp.matrix([[mp.exp(x/2)*ker(r-1,u,v,x)for u in a] for v in a])
 def D(a,b,u,v):
  return mp.exp((a-b)*u)*a/b if u==v else (mp.exp(a*u)-mp.exp(a*v))/(mp.exp(b*u)-mp.exp(b*v))
 def f(m):return mp.eigsy(m,eigvals_only=True)
 for g in [lambda u,v:D(r,1,u,v), lambda u,v:D(1,r-1,u,v),lambda u,v:D(r,r-1,u,v),lambda u,v:D(r/2,1/2,u,v)]:
  V=[mp.matrix([[z[i,j]*g(u,v) for j,v in enumerate(a)]for i,u in enumerate(a)])for z in [K,K-J,K+J]]
  print([sum(k<0 for k in f(m))for m in V],end=' ')
 print()
for r in [1.001,1.1,1.22,1.3,1.333333,1.5,1.7,1.96]:print(r,end=' ');test1(r)
