from math import comb,inf
from fractions import Fraction
def evaluate(p,b,l,S=.5,cs=.25,debug=False,Q=float):
 a=p-b
 c=2*b-2
 assert a>=2
 T,Kprev=Q(1),0
 lastb,ratio,r0=0,0,0
 N=P=0
 for j in range(l):
  h=l-j;d=p+j;e=p-2*b+j
  A=comb(2*a+j-1,j);K=comb(c+h,h)
  C=p*A*K;D=T*d*K
  bn=T*e/(p*comb(2*a+j,j+1)+e*T)
  beta=T*e*(e*K-d*comb(c+h-1,h-1))/(d+e)**2
  Cn=p*comb(2*a+j,j+1)*comb(c+h-1,h-1)
  y=lastb/(C*(1-S))+1/(Cn*bn*S)
  cap=cs*min(C,Cn)
  if 1+beta*y<=0: return -inf,j
  w=min(beta/(1+beta*y),cap)
  P0=Q(2*a*(2*a-1)*(2*a-2))/((j+2*a)*(j+2*a-1)*(j+2*a-2))
  if debug:print(j,'D/C %.4g'%float(D/C),'beta/C %.4g'%float(beta/C),'beta*y %.4g'%float(beta*y),'w/C %.4g'%float(w/C),'wP0 %.5g'%float(w*P0))
  if w<0:N-=w*P0
  else:P+=w*P0
  T=(p*comb(2*a+j,j+1)+e*T)/(d+1)
  lastb=bn
 return (P/N if N else inf),P-N
if __name__=='__main__':
 for b in [2,3,4]:
  for p in range(2*b+1,19):
   z=[(evaluate(p,b,l)[0],l) for l in range(1,20*p+1)]
   print(p,b,*['%d:%.4g'%(l,z[l-1][0]) for l in [p,2*p,3*p,5*p,10*p,19*p]],min(z),max((l for q,l in z if q<1),default=0))
