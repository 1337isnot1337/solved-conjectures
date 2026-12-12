from quad import *
def fn(t):
 z,h=t
 D=.5+z*(.5+h);p=.5+z*(.5-h)
 u=(2*D+p-Y)/2;g=(2*p+D-Y)/2
 B=z*(beta-(.75+h*h)*z)
 if min(D,p,u,g,B)<0 or max(D,p)>1:return 1
 return 1-p-B/g
for sel in [-100,0,.5]:
 op=differential_evolution(fn,[(0,.35),(sel,30)],tol=1.e-6,atol=1.e-9,seed=11,popsize=12,maxiter=160)
 print(op.fun,op.x)
