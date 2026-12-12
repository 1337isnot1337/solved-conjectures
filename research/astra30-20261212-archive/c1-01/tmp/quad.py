from dualz import *
from scipy.optimize import differential_evolution
delta=1.5-Y;beta=.25-delta/2;theta=.25+delta/2
def objj(t,verbose=False):
 c,r,a,b,d,e=t
 S,Y=c*2*beta/delta*r,c*2*beta/delta*(1-r)
 A=1-a*a;B=1-d*d;M=A*B-(1-a)*(1-d)*(1-b)*(1-e);R=A+b*b;V=B+e*e
 H=beta-delta*(S+Y)/2
 L=H+delta*(1+(S*R+Y*V)/2)
 R0=H*R+L-H;V0=H*V+L-H
 K=S*A+Y*B+S*Y*M
 h=(Y*V0-S*R0)/(4*L)
 q=3/4*(L+S*R0+Y*V0)-H*K-L*h*h
 if verbose:
  Z=.75+h*h;U=.75+h/2;G=.75-h/2
  print(q,h,S,Y,Z+U*S+G*Y,H/(Z+U*S+G*Y))
 return q
if __name__=='__main__':
 for seed in range(5):
  op=differential_evolution(objj,[(0,1)]*6,tol=1.e-6,atol=1.e-9,seed=seed,popsize=7,maxiter=130)
  print(op.fun,op.x,flush=True)
  objj(op.x,True)
