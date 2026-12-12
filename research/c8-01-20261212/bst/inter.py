from opbound import *
def R(n,L,A):
 # all assignments, ignoring initial column size
 return sum(A[n][L:min(n+1,L*2)])/minf(n,L)
def R1(n,L,A):
 return E1(n,L,A)
def R2(n,L,d):
 v=(L+n/L)/2
 g= sqrt(v*v-(v-1)**2/12)
 return min(1.,(d[n]*exp(n*log(g)-lgamma(n+1)))*sqrt(L/(n//2)))
def I(n,d,A,s=False):
 lo=isqrt(n-1)+1
 k=max((min((R1 if s else R)(n,L,A),R2(n,L,d)),L) for L in range(lo,3*n//4+1))
 q=next((i for i in range(n//4+1) if R(n,n-i,A)<=9/(n*(n-1))),None)
 return k,q
if __name__=='__main__':
 N=220;d=D(N);a=counts(N)
 for s in [False,True]:
  tot=0;last=0
  for n in range(45,N+1):
   (k,L),q=I(n,d,a,s);e=max(0,k-9/(n*(n-1)))
   if e:last=n
   tot+=e
   if n<=59 or n in [60,65,70,75,80,85,90,100,125,150,200,220]:print('i',s,n,L,'R',logfmt(k),'ex',logfmt(e),'q',q)
  print('loss',tot,last,flush=True)
