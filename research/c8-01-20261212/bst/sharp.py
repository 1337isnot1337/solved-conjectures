from inter import *
a=counts(132);d=D(132)
def score(n,improve):
 def bd(L):
  r=R1(n,L,a)
  v=(L+n/L)/2
  if improve&1:v=sqrt(v*v-(v-1)**2/12)
  h=(d[n]*exp(n*log(v)-lgamma(n+1)))*(sqrt(2*L/n) if improve&2 else 1)
  return min(r,h)
 return max((bd(L),L) for L in range(isqrt(n-1)+1,3*n//4+1))
for im in range(4):
 z=[(score(n,im)[0],n,score(n,im)[1]) for n in range(54,130)]
 for k in [4,5,6,7,8]:
  ex=sum(max(0,w-k/n/(n-1)) for w,n,L in z)
  print(im,k,round(ex,5),round(2/3-.18242-k/53-ex,5),round(.69-.18242-k/53-ex,5))
 print('samples',[(n,L,round(w,5)) for w,n,L in z if w>8/n/(n-1)][:8])
