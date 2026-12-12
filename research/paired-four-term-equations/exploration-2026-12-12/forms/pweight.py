import numpy as np
from math import ceil
def params(a,b,n=2048):
 r=b/a;m=ceil(r)
 k=np.arange(1,m+1,2)
 lam=2-2*np.cos(np.pi*k/(m+1))
 res=4/(m+1)*np.sin(np.pi*k/(m+1))**2
 def inv(p):
  out=0
  for l,v in zip(lam,res):
   out+=v/(l-p)
  return out
 def vals(t):
  def Z(k):return np.sinc(k*t)**2/np.sinc(t)**2
  return Z(a),Z(b)
 def test(prob):
  angle=(np.arange(n)+.5)/n
  def avg(k):
   t=(angle[:,None]+np.arange(k)[None,:])/k
   t=np.minimum(t,1-t)
   A,B=vals(t)
   p=prob(t,A,B,lam[0])
   if k==a:v=A*inv(p)
   else:v=1/(2/r/B+r*r*p/A)
   return v.sum(axis=1)
  z=8/r*avg(a)*avg(b)
  return z[0],max(z),angle[z.argmax()]
 return test,lam[0]
if __name__=='__main__':
 for a,b in [(1,j)for j in range(4,17)]+[(2,9),(2,11),(2,13),(2,15),(3,13),(3,14),(3,16),(4,17),(4,19),(4,21),(5,21),(10,41),(10,43),(10,49),(9,46),(10,51)]:
  test,_=params(a,b,256)
  lst=[]
  for t in range(1,20):
   p=t/20
   lst.append((test(lambda _,A,B,L:p*L),p))
  val,p=min(lst,key=lambda x:x[0][1])
  print(a,b,round(b/a,2),'p',p,np.round(val,4),flush=True)
