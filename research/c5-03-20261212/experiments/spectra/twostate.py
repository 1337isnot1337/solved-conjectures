import numpy as np, sympy as sp
from scipy.optimize import brentq
x=sp.symbols('x')
def f(t,k,e):
 return (1-t)/(1-t**k) if not e else 1-t/(1+t**k)
for k in range(1,11):
 for l in range(k,80):
  for e in (0,1):
   for g in (0,1):
    def eq(t):return f(t,k,e)+f(t,l,g)-1
    a,b=(5**.5-1)/2+1e-9,2**-.5-1e-9
    if eq(a)*eq(b)>0:continue
    t=brentq(eq,a,b)
    if any(1/t-1 < f(t,d,h) if not h else 1/t-1 < 1-f(t,d,h) for d,h in ((k,e),(l,g))):continue
    p=sp.factor(sp.cancel(eq(1/x))).as_numer_denom()[0]
    r=[s for s,i in sp.factor_list(p)[1] if abs(float(s.subs(x,1/t)))<1e-4]
    if r:
     z=sorted(abs(m) for m in np.roots(sp.Poly(r[0]).all_coeffs()))
     print(k,e,l,g,1/t,f(t,k,e),r[0],z[-2] if len(z)>1 else 0,flush=True)
