from inter import *
a=counts(181);d=D(181)
def score(n,improve):
 def bd(L):
  r=R1(n,L,a)
  v=(L+n/L)/2
  if improve&1:v=sqrt(v*v-(v-1)**2/12)
  h=(d[n]*exp(n*log(v)-lgamma(n+1)))*(sqrt(2*L/n) if improve&2 else 1)
  return min(r,h)
 return max((bd(L),L) for L in range(isqrt(n-1)+1,3*n//4+1))
from math import ceil
for im in [0,1]:
 vals=[]
 for n in range(54,181):
  k,L=score(n,im)
  v,m=max((R(n,n-j,a),j) for j in range(13,n//2+1))
  vals.append((max(k,v),k,v,n,L,m))
 print(im,[sum(y[i] for y in vals) for i in range(3)],sum(ceil(y[0]*1000000) for y in vals)/1e6)
 print([(round(t,7),n,L,m) for t,k,v,n,L,m in vals if n in (54,60,65,70,80,90,100,120,140,160,170,180)])
