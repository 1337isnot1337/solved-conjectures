from threshold import *
def flog(n):return lgamma(n+1)
def lc(n,k):return flog(n)-flog(k)-flog(n-k)
def V(n,L):return (L+n/L)/2
def ps(n,P):
 a=(n+1)//2
 return log(P[n])+.5*(a*log(2)+lgamma(n/2+1)-lgamma(n/2-a+1))-flog(n)+log(n*(n-1)/8)
def coarse(n,L,P):
 i=min(2*L-1,n-L)//2; N=n//2
 u=(n-1)//L
 s=N*log(2) if i>=N//2 else lc(N,i)+log(i+1)
 return log(P[n])+log(n*(n-1)/8)+s+lc(L+u,u)-lc(n,L)
if __name__=='__main__':
 P=part(3600)
 for n in [250,300,400,450,500,550,600,650,700,750,800,900,1000,1100,1300,1500,2000,2500,3000,3500,3600]:
  s=ps(n,P);v=exp(-s/n)
  L=int(v+sqrt(v*v-n))
  g,m=max((coarse(n,i,P),i) for i in range(L+1,3*n//4+1))
  print(n,L,round(L/sqrt(n),2),round(g,2),m,'Rstart',next((l for l in range(ceil(sqrt(n)),3*n//4) if coarse(n,l,P)<0),None))
