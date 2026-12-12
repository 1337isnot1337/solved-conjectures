import sys,pickle,math,time,warnings
import numpy as np,scipy.sparse as sp,scipy.linalg as la
from scipy.optimize import linprog
from m3run import clip
warnings.filterwarnings('ignore')
maps,E,PSD,region,U=pickle.load(open('m3.pkl','rb'))
A,D=pickle.load(open('base5.pkl','rb'))
n=A.shape[1];m=region[-1][3];o=np.array(sum([e[-1]for e in region],[]))
def calc():
 k,z=pickle.load(open(sys.argv[1],'rb'))
 X=np.load(sys.argv[1]+'.npz')
 p,r=X['p'],X['r'];print('stage',k)
 L=[];scale=[];ids=[]
 for name,(S,P,v) in D.items():
  sc=1/np.sqrt((S.power(2).T@(1./v)).mean())
  scale.append(sc);ids.append(name)
  L.append((sc*(S@p)/v)[P])
 rs=np.empty(m)
 for name,h,a,b,O in region:rs[a:b]=1/np.sqrt(np.mean(1./o[a:b]))
 for name,h,s,k,I,mult in PSD:
  sc=rs[I[0]]*np.sqrt(mult)
  scale.append(sc);ids.append((name,h,s))
  L.append((sc*(r/o))[np.array(I).reshape(k,k)])
 # One Douglas-Rachford step near the current point
 Q=[]
 for j,(a,b,sc,label)in enumerate(zip(L,z[2:],scale,ids)):
  d=clip(2*a-b)-a
  l,v=la.eigh(d*sc*1.e6)
  mask=l>1.e-5
  if j<4 or j%6==4:print(label,'eigs',len(l),mask.sum(),round(l.min(),5),round(l.max(),4))
  Q.append((label,l[mask],v[:,mask].T))
 return Q
def costs(Q,eps=0.,save=None):
 qp=np.zeros(n);qr=np.zeros(m)
 for j,(label,l,V)in enumerate(Q):
  mask=l>eps
  W=(V[mask].T*l[mask])@V[mask]
  if j<4:
   S,P,v=D[label]
   qp+=S.T@(np.bincount(P.ravel(),weights=W.ravel())/v)
  else:
   name,h,s,k,I,mult=PSD[j-4]
   np.add.at(qr,I,W.ravel())
 return qp,qr/o
def dual(keep=True):
 h=A.shape[0]
 N=h+len(maps)+len(E)
 i,j=np.nonzero(A)
 x=list(i);y=list(j);v=list(A[i,j].astype(float))
 for k,(z,R)in enumerate(maps.items(),h):
  for t,c in U[z].items():x.append(k);y.append(t);v.append(c)
  for u in R:x.append(k);y.append(u+n);v.append(-10.)
 for k,row in enumerate(E,h+len(maps)):
  for t,c in row:x.append(k);y.append(t+n);v.append(c/o[t])
 B=sp.csc_matrix((v,(y,x)),shape=(n+m,N))
 return B
def solve(Q,eps=0.):
 a,b=costs(Q,eps)
 print('costs',a.min(),a.max(),b.min(),b.max())
 B=dual()
 C=sp.hstack((B,np.ones((n+m,1)))).tocsc()
 rhs=-np.r_[a,b]
 cost=np.zeros(C.shape[1]);cost[-1]=-1
 t=time.time()
 res=linprog(cost,A_ub=C,b_ub=rhs,bounds=(None,None),options={'threads':1},method='highs-ds')
 if res.success:
  print('MARGIN',res.x[-1], 'lambda',np.max(abs(res.x[:-1])),(abs(res.x)>1.e-6).sum(),'actual',(rhs-B@res.x[:-1]).min(),'time',time.time()-t)
  if res.x[-1]>0:
   pickle.dump((Q,res.x),open('strict.pkl','wb'))
 else: print('failed',res.message)
 return res
if __name__=='__main__':
 Q=calc();pickle.dump(Q,open('dual.pkl','wb'))
 solve(Q)

