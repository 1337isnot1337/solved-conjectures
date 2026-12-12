from fsmall import *
from itertools import combinations
from pathlib import Path
cycles=[[16],[4,12],[12,4],[6,10],[10,6],[8,8],[4,4,8],[8,4,4],[4,6,6],[6,4,6],[4,4,4,4]]
def pairdata(k):
 S=states(k)
 M=np.zeros((comb(15,k),16),int)
 M[:,0]=1
 for i,v in enumerate(combinations(range(1,16),k)):M[i,list(v)]=1
 def pairs(parts):
  left=[];right=[]
  a=0
  for r in parts:
   left.extend((j,j+1)for j in range(a,a+r,2))
   right.extend((j+1,a+(j+2-a)%r)for j in range(a,a+r,2))
   a+=r
  def id(edges):
   return sum(M[:,i]*M[:,j]*(1 if i*j else 5)for i,j in edges)
  f,g=id(left),id(right)
  return np.bincount(np.minimum(f,g)*10+np.maximum(f,g),minlength=100).reshape(10,10)
 K=np.stack([pairs(c)for c in cycles])
 A=np.array([np.outer(x,x)-np.diag(x)for x in S])
 A=A+A.transpose((0,2,1))
 A=A*(2.-np.eye(10))/4.
 ii,jj=np.triu_indices(10)
 n=comb(15,k)
 assert np.allclose(A[:,ii,jj].sum(axis=1),105)
 assert np.all(K.sum(axis=(1,2))==n)
 R=np.hstack([A[:,ii,jj].T,-K[:,ii,jj].T*105/n])
 return S,R[np.any(R,axis=1)]
def easy():
 S,R=pairdata(6)
 X=np.vstack([R,np.r_[np.zeros(len(S)),np.ones(11)]])
 b=np.zeros(len(X));b[-1]=1
 print('matrix',X.shape,time.process_time())
 for m in range(3,7):
  for jmax in range(6-m,min(8,(15-m)//2)+1):
   cost=[int(h<=m and j<=jmax and not d+e)for h,j,d,e in map(tag,S)]
   z=so.linprog(np.r_[cost,np.zeros(11)],A_eq=X,b_eq=b,options={'threads':1})
   print(m,jmax,z.status,round(z.fun*5005,4),time.process_time(),flush=True)
def combine():
 q=Setup()
 mats=[];rhs=[]
 n=len(q.col)
 for k in range(3,7):
  S,R=pairdata(k)
  if k==6:q.nodes[k]=S
  i=[q.col.setdefault((k,x),len(q.col))for x in S]
  mats.append((R,i));rhs.extend([0.]*len(R))
 w=len(q.col)
 Z=sp.hstack([q.A,sp.csr_matrix((q.A.shape[0],w+11-n))])
 for R,i in mats:
  z=sp.coo_matrix((np.ones(len(i)+11),(np.arange(len(i)+11),np.r_[i,np.arange(w,w+11)])),shape=(len(i)+11,w+11)).tocsr()
  Z=sp.vstack([Z,sp.csr_matrix(R)@z])
 q.col.update({('cycle',i):w+i for i in range(11)})
 q.A=Z.tocsr()
 q.b=np.r_[q.b,rhs]
 print('sized',q.A.shape,time.process_time(),flush=True)
 for m in (3,4):
  z=q.optimize(lambda h,j,d,e:((h<=m and not d+e)))
  if z.status==0:print('cycles',z.x[-11:],flush=True)
if __name__=='__main__':
 easy()
 if len(sys.argv)>1:combine()
