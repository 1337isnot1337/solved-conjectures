import math as m
from math import log,exp
def test(t,r=.6,c=.16,C=.24,verbose=0,k=10):
 z2=t+t*t;z4=z2+t**4
 pr=[t/z2,t**2/z2,t/z4,t**2/z4,t**3/z4,t**4/z4]
 ex2=sum(p*j for p,j in zip(pr,[1,2]))
 ex4=sum(p*j for p,j in zip(pr[2:],[1,2,2,4]))
 def best(d):
  fails=[pr[0],0] if d==2 else [sum(pr[2:4]),pr[2]-pr[4]+pr[3],pr[2]-pr[4],0]
  if d==4:fails[1]=min(fails[1],(fails[0]+fails[2])/2)
  assert all(fails[i]-fails[i+1]>=fails[i+1]-fails[i+2] -1e-12 for i in range(len(fails)-2))
  z=1e8
  for k in range(d):
   short=fails[k:]
   for j in range(15):
    v=short[0];w=v-short[min(1,len(short)-1)]
    x=min(r,max(0,1/c-(1-v)/w)) if w>0 else 0
    val=-log(1-v+w*x)+c*(j*r+x)+C*k
    if val<z:z=val;at=(k,j,round(x,3))
    short=[(1-r)*s+r*u for s,u in zip(short,short[1:]+[0])]
  return z,at
 a=-log(t)
 k2,A=best(2);k4,B=best(4)
 b2=a/2+(log(z2)+(c*ex2-k2)/k)/2
 b4=a/2+(log(z4)+(c*ex4-k4)/k)/4
 if verbose:print(t,c,pr[:1],k2,A,k4,B,b2,b4)
 return b2,b4,k2,k4
if __name__=='__main__':
 for t in [.696,.7,.704,.707]:
  for c in (.14,.16,.18,.20,.22,.24):
   print(t,c,*[round(x,6) for x in test(t,r=.59 if t>=.696 else .595,c=c)])
