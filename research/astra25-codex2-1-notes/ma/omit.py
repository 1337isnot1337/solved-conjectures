from samples import *
rng=np.random.default_rng(10);n=18
best=np.zeros(4)
coeffs=[(i-np.arange(1,i+1)*.5)/i for i in range(n)]
for z in range(500):
 s=rng.random(); angle=rng.uniform(-np.pi,np.pi)
 U,c,A,B,D,X=matrices([(s,0),(0,angle)],n)
 for r in [0,1,2,3,4]:
  b=B.copy();b[1]+=r*s*np.exp(1j*angle)
  a=np.zeros_like(c[:n]);a[0]=1
  for i in range(1,n): a[i]=-(b[1:i+1]*coeffs[i])@a[i-1::-1]
  if r==0: assert max(abs(a-c[:n]))<1e-9
  E=np.convolve(b[2:],a)[:n]
  F=np.cumsum(abs(a)**2)
  H=np.cumsum(abs(E)**2)
  score=np.array([np.max(H-F),np.max(H-np.arange(1,n+1)),np.max(F+H-2*np.arange(1,n+1)), np.max(F*H-np.arange(1,n+1)**2)])
  if score[0]>best[0]:q=(s,angle,r,H-F)
  best=np.maximum(score,best)
print(best,q if best[0]>0 else '-')
