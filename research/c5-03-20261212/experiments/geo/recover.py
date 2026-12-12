import math,bisect
def test(b,h=17):
 a=1/(b*(b-1))
 z=[0.]
 best=0
 for q in range(1,h+1):
  z=sorted(z+[v+b**(q-1) for v in z])
  y=0;maxd=a
  for p,t in zip(z,z[1:]):
   if t-p>a+1.e-10:y=t
   maxd=max(maxd,t+a-y)
  if maxd>=b**q*(1+1e-10):return q,round(maxd/b**q,4)
  best=max(best,maxd/b**q)
 return h,round(best,4)
for b in [1.62,1.69,1.71,1.74,1.75,1.755,1.76,1.767,1.77,1.78,1.79,1.8,1.81,1.82,1.83,1.84,1.85,1.86,1.88,1.9,1.95]:
 print(b,test(b,15),flush=True)
