from math import comb
from fractions import Fraction
def run(p,b,l,one=False,Q=float):
 a=p-b
 def gr(a,j):return comb(2*a+j-1,j) if a>0 and j>=0 else int(j==0)
 def A(j):return gr(a,j)
 def k(h):
  if one:return comb(2*b+1+h,h)-(h>0)*Q(1)/2*comb(2*b+h,max(0,h-1))
  return comb(2*b-2+h,h)
 def sigma(j,i):
  u=gr(a-1,j-i)
  v=gr(a-2,j-2*i)
  return Q(A(j))/(a*(i+1)*u)+Q((a-1)*A(j)*v)/(a*u*u)-1
 gamma=Q(p)/(3*(2*p-1))
 T=Q(1)
 for j in range(l):
  h=l-j;d=p+j;e=d-2*b
  C=p*A(j)*k(h);D=d*T*k(h);N=p*A(j+1)*k(h-1)
  nb=e*T/(p*A(j+1)+e*T)
  beta=T*e*(d*k(h-1)-e*k(h))/(d+e)**2/C
  if beta>0:
   s01=sigma(j,0);s11=sigma(j+1,1)
   c=[beta/gamma,2*beta*s01,2*beta*s11*C/N,2*beta*(D-C)/D,2*beta*C/N/nb]
   yield sum(c),l,j,c
  T=(p*A(j+1)+e*T)/(d+1)
if __name__=='__main__':
 for b in [1,2,3]:
  for p in range(2*b+1,11):
   for one in [int(p==3)]:
    d=max((entry for l in range(1,19*p+1) for entry in run(p,b,l,one)),default=None)
    print(p,b,one,d and (round(d[0],3),*d[1:3],list(map(lambda x:round(x,3),d[3]))),flush=True)
