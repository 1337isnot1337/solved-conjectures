from math import sqrt
from scipy.optimize import differential_evolution as de
import numpy as np
gam=1-2*1.4638772269613257/3
def calc(x,detail=0):
 la,v,d,J,C=x[:5];h=x[5]if len(x)>=6 else gam
 e=h/la;r=(1+e)/2;T=la*v;k=la/v
 M=(1+d+J)*.5;P=M-J; L=.5-d-1.5*(gam*(1+la)+h);b=(M+P+L)/3
 a=M-1/3;theta=1/3+d
 margin=T*(r*d-e*M)
 lx=[M-r,P-L,.666666666667-M,d-v*h,C-d,L-2*sqrt(d/3),
     k*r-L,1-L-(1-r)*k-C*(1-1/v**2),L+k*(1-r-C/T)-2*C,L-C-d,
     margin-(M-b-J*M),margin-(P-L)*C,(M-r)*T-(M-b)]
 c0=(L-sqrt(max(0,L*L-4*d/3)))/2;c0=max(c0,d)
 lx.append(C-c0)
 g=theta*theta+4*C*(C-L)
 B=1/3+c0
 if L<theta:B=max(B,theta/2+C+sqrt(max(0,g))/2)
 lx.append(1/3+C-B)
 # X-costs rescaled by lambda+1
 cost=(1+1/v);z=d+h;X=cost*C
 R=min(C,L-C);s=max(0,2*C-L);eps=X-z
 # lower bounds on S=pairs
 S0=(1+v)*(a+d-R)
 S1=(1+v)*C-(cost*R-z)
 S2=a*(1+1/v)-(cost*R-z)
 S3=(1+v)*a-(cost*R-z) if 2*C+a>1/3 else -1
 S=max(S0,S1,S2,S3)
 # price contribution active K or all cheap
 def trial(A,B1):
  # active >= B1, K total >= a
  l0=(1+v)*B1
  # # if K active+a and B1
  p=m=(1-r-e+R/T)*k-B1
  mu=T*(1-r)+M-1+d-v*h-(v*v-1)*B1
  xx=(la+1)*(1-(la*r+M)/(la+1))+cost*R-z-l0
  return p,mu,xx
 B1=max(B,2*C)
 if 2*C+a>1/3:B1=max(B1,a+C)
 xx=trial(a,B1)
 if detail: 
  print('lambda v d J C h',np.round([la,v,d,J,C,h],8))
  print('M P L T k C B1',np.round([M,P,L,T,k,C,B1],6),'a',round(a,5))
  print('lx',np.round(lx,5),'S-X',np.round([t-eps for t in [S0,S1,S2,S3]],6),'cap',np.round(xx,6),flush=True)
 return lx,S-eps,list(xx)
def obj(x,mode=0):
 lx,S,xx=calc(x)
 if mode==0:return -min(lx+[-S])
 if mode==1:return -min(lx+xx)
 if mode==2:return max(0,-min(lx))*100+S
 if mode==3:return max(0,-min(lx+xx))*100+x[1]
 if mode==4:return max(0,-min(lx+xx))*100+1-x[1]
 if mode==5:return max(0,-min(lx+xx))*100+x[3]
 if mode==6:return max(0,-min(lx+xx))*100+1-x[3]
domb=[(1.,5.),(1.,3.8),(.024,.1),(0.,.31),(.024,.26)]
if __name__=='__main__':
 for mode in range(7):
  sol=de(obj,domb,(mode,),popsize=4,maxiter=90,seed=1481+mode,tol=.0001,polish=False)
  print('objective',mode,sol.fun,flush=True)
  calc(sol.x,1)

