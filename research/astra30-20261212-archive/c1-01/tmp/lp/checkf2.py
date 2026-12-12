from fcut import *
for lo,hi in [(1,1.41421),(1,1.001),(1.001,1.1),(1.1,1.22),(1.22,1.41421)]:
 res=differential_evolution(f,[(1.,2.8),(.5,.666667),(1.,1.23),(lo,hi)],popsize=15,maxiter=240,tol=1e-6,seed=12);f(res.x,True)
