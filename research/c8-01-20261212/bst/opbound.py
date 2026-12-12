from derplus import *
from math import sqrt,log,exp,lgamma
def D(N):
 d=[1.]+[0.]*N
 for j in range(N,1,-1):
  for i in range(j,N+1):d[i]+=sqrt(i-i%j)*d[i-j]
 return d
def E2(n,L,d):
 avg=(L+n/L)/2
 return d[n]*exp(n*log(avg)-lgamma(n+1))
if __name__=='__main__':
 N=160
 d=D(N);a=counts(N)
 for n in [21,24,28,30,34,36,40,42,44,46,48,50,52,54,56,60,70,80,90,100,120,140,160]:
  lo=isqrt(n-1)+1
  e,k=max((min(E1(n,L,a),E2(n,L,d)),L) for L in range(lo,3*n//4+1))
  print(n,lo,k,logfmt(e),logfmt(E2(n,lo,d)), 'interior',logfmt(max((min(E1(n,L,a),E2(n,L,d))) for L in range(lo,3*n//5+1))))
