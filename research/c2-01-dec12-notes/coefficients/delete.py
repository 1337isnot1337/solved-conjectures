from fractions import Fraction as F
import math
def paths(L):
 if L==0:yield ()
 for i in range(1,L+1):
  for x in paths(L-i):yield (i,)+x
def D(a,L):return F(a,a+L)*math.comb(2*(a+L),L)
def prof(a,L):
 W=[F(0)]*L
 for r in paths(L):
  init=0;Pr=F(1)
  for m in r:
   Pr*=F(2*(a+init),L-init)
   init+=m
  Pr/=D(a,L)
  init=0;density={}
  for i,m in enumerate(r):
   c=L-init
   if i==0:density={c:F(c)}
   else:
    density={k:F(c,k-c)*(-v) for k,v in density.items()}
    density[c]=-sum(density.values())
   for k,v in density.items():
    W[k-1]+=m*(a+init+F(m,2))*Pr*v/(L*(a+F(L,2)))
   init+=m
 return W
def bs(W):
 return [sum(F(math.comb(j,i),math.comb(len(W)-1,i))*w for i,w in enumerate(W[:j+1]))for j in range(len(W))]
if __name__=='__main__':
 for a in [1,2,5]:
  for L in range(2,9):
   W=prof(a,L)
   print(a,L,'density',','.join(str(round(float(v),4))for v in W),'bernstein',','.join(str(round(float(v),3))for v in bs(W)))
