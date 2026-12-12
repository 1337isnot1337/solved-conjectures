import numpy as np
from scipy.optimize import minimize
from math import pi,cos,sqrt
from stripq import local
l=6;m=7
S=np.linspace(0,1,161)
def elements(q,x):
 a,b,g,c,d,k=x
 z=(a,b,c,d,k)
 A,B=local(q,z)
 H=np.eye(q+2)
 H[q:,q:]=0
 A+=H*(3*g/8)
 B-=H*(g/4)
 C=H*(g/16)
 M=np.block([[A,B],[B.T,A]])
 D=np.block([[C,0*C],[B,C]])
 return M,D

def edge(q,r,x):
 a,b,g,c,d,k=x
 P=np.zeros((q+2,r+2))
 g1=int(r>q)
 for i in range(l):P[i,i+g1]=1
 B=-P*(b+g)/4;C=P*g/16
 B[q+g1,g1*(r-1)]=1
 B[q+g1,r+g1]=-k/d
 return np.block([[C,0*C],[B,C]])
def ends(q,x,depth=7):
 A,B=elements(q,x);L=R=A;C=B
 for _ in range(depth):
  z=np.linalg.inv(R+L-A)
  L,R,C=L-C@z@C.T,R-C.T@z@C,-C@z@C
 return R,L
def seam(x):
 a,b,g,c,d,k=x
 tau=4/d;nu=1/c+k/d
 delta=(sqrt(tau*tau+4*tau*nu)-tau)*.5
 M=[ends(q,x)for q in (l,m)]
 ev=[]
 for q,r,w,v in [(l,m,M[0][0],M[1][1]),(m,l,M[1][0],M[0][1])]:
  f=int(q>r)
  B=edge(q,r,x)
  T=np.block([[w,B],[B.T,v]])
  T[2*q+2+f,2*q+2+f]+=delta-k/d
  y=np.zeros(len(T))
  y[2*q+4+f*(r-1)]=1;y[2*q+4+r+f]=-k/d
  T-=np.outer(y,y)/(tau+k/d+delta)
  ev.append(np.linalg.eigvalsh(T)[0])
 return np.array(ev)
def cap(q,u):
 P=1.;Q=2-u
 for i in range(2,q+1):P,Q=Q,(2-u)*Q-P
 return Q/(P+1.)
def ratios(x,r=6):
 a,b,g,c,d,k=x
 h=c+d*S/(1+k*S)
 cost=1/a
 for w,n in [(.25,2),(.75,2),(1.,1)]:
  cost=cost+n*S/((a-b*w-g*w*w)*S+2*w/r)
 cost*=8/(r*r*l)
 v=a-b*S-g*S*S
 return np.array([max(cost/h)-1,max(h/cap(l,v))-1,max(h/cap(m,v))-1])
p=[.125629,.153565,.091669,.2952,1.431,.462566]
if __name__=='__main__':
 print('initial',p,ratios(p),seam(p),flush=True)
 def obj(x):
  a,b,g,c,d,k=x
  if min(x)<0 or b+g>2/m or b+g-a>1/m or a>=2-2*cos(pi/8):return 10+sum(x)
  ratios0=ratios(x)
  return max(max(ratios0),np.max(-seam(x)*4) if max(ratios0[1:])<0 else max(ratios0[1:])+.01)
 for j in range(5):
  options={'maxiter':180,'xatol':1e-6}
  if j:options['initial_simplex']=np.vstack([p,p*(np.ones((6,6))+np.eye(6)*(.014/j))])
  z=minimize(obj,p,method='Nelder-Mead',options=options)
  p=z.x
  print('fit',j,round(z.fun,7),np.round(p,7),np.round(ratios(p),6),np.round(seam(p),7),flush=True)
