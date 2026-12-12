from math import *
def part(N):
 p=[1]+[0]*N
 for j in range(2,N+1):
  for i in range(j,N+1):p[i]+=p[i-j]
 return p
def th(n,P):
 h=0
 for k in range(n//2+1):
  if not k%2:h+=comb(n//2,k//2)
  if h*P[n]*n*(n-1)*(n-k+1)<=8*comb(n,k)*(n-2*k+1):return k
def interR(n,L):
 c=2.57*sqrt(n)+2*log(n+1)
 def H(x):return -x*log(x)-(1-x)*log(1-x)
 x=L/n
 g=n*(H(x)-.5*H(min(.5,2*x)))
 u=ceil(n/L)-1
 return c+log(comb(L+u,u))-g
if __name__=='__main__':
 P=part(5000)
 for n in [180,200,210,220,230,240,250,260,270,280,300,320,350,400,450,500,550,600,700,800,1000,1200,1500,2000,3000,4000,5000]:
  k=th(n,P)
  l=next((j for j in range(isqrt(n)+1,3*n//4) if interR(n,j)<=-log(n*(n-1.)/8)),None)
  # crude norm ≤ p(n) (n!!)^(1/2)
  s=2.57*sqrt(n)+0.5*sum(log(i) for i in range(n,0,-2))-lgamma(n+1)+log(n*(n-1)/8)
  V=exp(-s/n)
  print(n,k,round(k/sqrt(n),2),l,round(V+sqrt(max(0.,V*V-n)),1))
