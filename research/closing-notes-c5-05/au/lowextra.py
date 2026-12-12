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
for r in [1.6,1.5,1.38,1.22,1.1,1.01]:
 for x in [0.25,2.25,5.73,10.05,21.85]:
  print(r,x,' '.join(str(n.round(test(r,m,h,x),4))for m,h in [(10,1.3),(14,2.27)]),flush=True)
