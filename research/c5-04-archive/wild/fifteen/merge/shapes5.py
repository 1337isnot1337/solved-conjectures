from functools import cache
from rd1 import *
from bounds import prof
from math import factorial
def dist(n,a):
 if not a:
  if not n:yield ()
  return
 for j in range(min(n,a[0])+1):
  for x in dist(n-j,a[1:]):yield (j,)+x
def patterns(z):
 if not z:yield ();return
 for i in range(z[0]//2+1):
  for d in dist(z[0]-2*i,z[1:]):
   for t in patterns([a-b for a,b in zip(z[1:],d)]):yield (i,*d)+t
def enc(v):return sum(int(x)<<(2*i)for i,x in enumerate(v))
@cache
def info():
 Z=np.array(list(patterns([1]+[3]*5)),np.int16)
 idx={enc(v):i for i,v in enumerate(Z)}
 edges=list(combinations(range(5),2))
 tri=[(i,j)for i in range(6)for j in range(i,6)]
 G=np.zeros((len(Z),6,6),np.int16)
 for j,(a,b)in enumerate(tri):G[:,a,b]=G[:,b,a]=Z[:,j]
 bad=np.zeros((len(Z),15),int)
 for j,(a,b)in enumerate([(0,k+1)for k in range(5)]+[(i+1,j+1)for i,j in edges]):
  bad[:,j]=(G[:,a,a]+G[:,a,b]+G[:,b,b]==(2 if a==0 else 3))
 hit=bad@(1<<np.arange(15))
 mult=np.array([6**5//np.prod([factorial(i)for i in r])//2**sum(r[j]for j,(a,b)in enumerate(tri)if a==b)for r in Z],np.int32)
 assert mult.sum()==2027025
 pmap=[]
 qmap=[]
 perms=[]
 for a in permutations(range(5)):
  f=[0,*[1+t for t in a]]
  i=[tri.index(tuple(sorted((f[u],f[v])))) for u,v in tri]
  pmap.append([idx[enc(t)]for t in Z[:,i]])
  qmap.append([*a,*[5+edges.index(tuple(sorted((a[u],a[v]))))for u,v in edges]])
  perms.append(a)
 d=np.zeros((len(Z),10,4),int)
 for k,(a,b)in enumerate(edges):
  i=a+1;j=b+1
  t=G[:,i,i]+G[:,j,j]+G[:,i,j]
  d[:,k,0]=(G[:,0,i]+G[:,0,j])*t
  for l,q in enumerate(x+1 for x in range(5)if x not in (a,b)):
   u=G[:,q,q]
   d[:,k,l+1]=(G[:,i,q]+G[:,j,q]+2*u==3)*np.where(u==0,1,t)
 return Z,hit,mult,np.array(pmap),np.array(qmap),d
if __name__=='__main__':
 Z,hit,mult,p,q,d=info()
 np.savez('color',Z=Z,hit=hit,mult=mult,p=p,q=q,d=d)
 print(len(Z),len(np.unique(p.min(axis=0))),len(set(hit)),(d[:,0,:].T@mult)*15/2027025,flush=True)
 with open('tt','w')as f:
  print(len(Z),file=f)
  for z in Z:print(enc(z),file=f)
  print(len(prof.cycles),file=f)
  for t in prof.cycles:print(len(t),*t,file=f)

