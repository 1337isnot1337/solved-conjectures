from exact import *
import model2
f=grid(H,n=1)
pr=model2.mk(**par,f=f)
lp,(p,nu,pi),tr,qq,pr=pr
print(tr)
r=lp.solve([(p[-1],1)])
print(r.status,r.message,r.fun)
if r.x is not None: print(r.x[p],r.x[nu])
