import gzip
from collections import Counter
import numpy as np
def profile(B):
 m=len(B)
 D=sum(not x&y for x in B for y in B)//2
 E=sum((x&y).bit_count()==2 for x in B for y in B)//2
 L=m*(m-1)//2-D+E+3*m/2-m*m/2
 P=E+3*m/2-m*m/8
 return [m,D,E,L,P,max(sum(t>>v&1 for t in B)for v in range(9))]
bl=[set(map(int,r.split())) for r in gzip.open('../ext/cases/k15/endgame/cert43.blocks.gz') if r.strip()]
def hull():
 for m in range(28,44):
  p=np.array([profile(b)for b in bl if len(b)==m])
  if len(p):print(len(p),p.min(0),p.max(0))
def readx(path):
 from joint import W,read
 from l import N,constraints
 x=np.load(path);m=int(round(220*x[1]))
 print(m,x[:6])
 _,_,cl,deg=constraints(m,96,27)
 p=len(x)-3
 for k in range(3):W[k][-1]=p+k
 def prob(s,i):
  return sum(x[W[s][ms]]*(-1)**((ms^i).bit_count()) for ms in range(32) if ms&i==i)/(1-x[1])
 def g(k,i):
  return sum(prob(k,t)for t in range(0,32,2)if (int(bool(t&6))+2*int(bool(t&24)))&i==i)
 M=g(0,1)*84;V=g(0,3)*840;E=g(2,3)*756;I=g(1,3)*1890
 print([round(a,3) for a in (M,V,E,I+2*E+1.5*M-(M+2*(V+E+I))*.5,E+1.5*M-(M+2*(V+E+I))*.125,M+2*(V+E+I)-M*M)])
if __name__=='__main__':
 hull()
 import sys
 for f in sys.argv[1:]:readx(f)
