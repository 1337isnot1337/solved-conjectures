from pr5 import *
import itertools as it
from functools import cache
Jp=[(2,2,1),(2,3,1),(2,4,1),(3,3,1),(3,3,2),(3,4,2)]
def lst(i,v):
 return (i.bit_count(),v.bit_count(),(i&v).bit_count())
def masks(a):
 i=(1<<a)-1
 for j in range(1,32):
  b=j.bit_count()
  if j!=i and j&i and g(*lst(i,j))<.45457:yield j
def Cs(a):
 i=(1<<a)-1; J=list(masks(a))
 if a==2:
  yield [j for j in J if j&1 or j.bit_count()==4]
  yield [j for j in J if j.bit_count()>=3]
 elif a==3:yield [j for j in J if j&8]
 elif a==4:yield J
def tup(a,b,d):
 return (a,b,d) if a<=b else (b,a,d)
def ids(a,j):return tup(*lst(2**a-1,j))
def inds(a,j,k):
 u,v=sorted([ids(a,j),ids(a,k)])
 return (Jp.index(u),Jp.index(v),(j&k).bit_count(),round(A(*lst(j,k)),9))
comparisons=sorted(set(inds(a,j,k) for a in range(2,5) for Lst in Cs(a) for j,k in it.combinations(Lst,2)))
def summarize(dv):
 for a in range(2,5):
  for J in Cs(a):
   Z=np.array([[dv[inds(a,j,k)] if k!=j else 0. for k in J] for j in J])
   print('C',a,len(J),round(np.linalg.eigvalsh(Z)[-1],4),np.round(Z.sum(axis=1),3))
def pcap(h,k):
 return np.minimum.reduce([(1.+h*t*(t-1)/2+k*v*(v-1)/2)/(t*v) for t in range(1,7) for v in range(1,7) if t+v<=8])
def calc(n,seed,e=False):
 rng=np.random.default_rng(seed)
 vals=[.5,2-np.sqrt(2),.4,np.sqrt(2)-1,.52,.48,1.]
 h=np.minimum(2.,np.exp(rng.uniform(-1.4,.9,n)))
 def get(h):
  p=np.where(rng.random(n)<.5,rng.choice(vals,n),rng.random(n))
  k0=np.maximum.reduce([np.maximum(p*p/h,(t*v*p-1-h*t*(t-1)/2)/(v*(v-1)/2)) for t in range(1,6) for v in range(2,8) if t+v<=8])
  k=np.minimum(2.,np.where(rng.random(n)<.25,k0,np.exp(rng.uniform(-2.7,.95,n))))
  p=np.minimum.reduce([p,pcap(h,k),np.sqrt(h*k)])
  return p,k
 p,k=get(h);q,l=get(h)
 t=np.where(rng.random(n)<.2,1-p,q)
 q=np.minimum.reduce([t,pcap(h,l),np.sqrt(h*l)]);w=np.maximum(0.,p+q-1.)
 for i in range(1,4):
  for j in range(1,4):
   for r in range(1,4):
    if i+j+r>5:continue
    w=np.maximum(w,(i*(j*p+r*q)-1-i*(i-1)*h/2-j*(j-1)*k/2-r*(r-1)*l/2)/(j*r))
 for i in [1,2,3,4]:
  for j in [1,2,3]:
   w=np.maximum(w,(i*p-np.sqrt(2*k*np.maximum(0.,1-i*j*q+i*(i-1)*h/2+j*(j-1)*l/2)))/j)
   w=np.maximum(w,(i*q-np.sqrt(2*l*np.maximum(0.,1-i*j*p+i*(i-1)*h/2+j*(j-1)*k/2)))/j)
 b=[R(*j,p)*np.sqrt(k/h) for j in Jp];c=[R(*j,q)*np.sqrt(l/h) for j in Jp]
 dv={}
 for t in comparisons:
  i,j,d,A=t
  y,z=b[i],c[j]
  D=np.maximum(0.,np.sqrt(y*z)-A*w)/np.sqrt((k-y)*(l-z))
  ii=np.argmax(D);dv[t]=D[ii]
  if e and D[ii]>0.:print(t[:3],round(A,3),round(D[ii],4),[round(float(x[ii]),3) for x in [p,q,h,k,l,w,y,z]])
 return dv
if __name__=='__main__':
 d=calc(90000,777,True)
 summarize(d)
