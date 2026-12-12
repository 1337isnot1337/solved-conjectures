from exact import *
from scipy.optimize import differential_evolution
def f(v,pr=False):
 la,M,F,mult=v
 r=.5+(.5-u)/la; b=u-la*(r-u); e=2*r-1
 T=la*mult;k=la/mult;P=F-M; L=3*b-F;al=M-1/3
 zw=max(al+F-1,al+T*e)
 if mult**2>1:zw=max(zw,(al+T*e+(mult**2-1)*(al-1/3))/(2-mult**2)) # requires ratio<2
 a=(al+(mult**2-1)*(zw+al-1/3))/T
 z=zw/T
 qmin=F*r-M*e-(P-L)*z
 # price integral: p(B t>k) may include Z
 crit=[M-r,2*M-F,F-1-T*e,L,k*r-L,1/3-zw, L+k*(1-r-z)-2*zw,1-L-k*(1-r)-(T-k)*z,qmin-r]
 if pr:print(v,r,b,L,P,al,k,T,z,a,zw,crit)
 return -min(crit)
if __name__=='__main__':
 res=differential_evolution(f,[(1.,6.),(.5,.666667),(1.,1.23),(1.,1.41421)],popsize=7,maxiter=80,seed=33);f(res.x,True)
