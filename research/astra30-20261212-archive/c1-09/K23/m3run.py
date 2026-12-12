import sys,pickle,time
import numpy as np,scipy.sparse as sp,scipy.linalg as la
from pathlib import Path
t0=time.time()
def nullmap(A):
 a=np.linalg.norm(A,axis=1);a[a==0]=1
 B=A/a[:,None];H=B.T@B
 l,v=la.eigh(H)
 assert not np.any((l>1.e-11)&(l<1.e-9))
 P=v[:,l<1.e-10]
 return P
def setup(am=1,cm=1,rm=1):
 maps,E,PSD,region,U=pickle.load(open('m3.pkl','rb'))
 A,D=pickle.load(open('base5.pkl','rb'))
 n=A.shape[1];m=region[-1][3];o=np.array(sum([e[-1]for e in region],[]))
 G=np.eye(n);blocks=[]
 for name,(S,P,v)in D.items():
  g=(S.T@sp.diags(1./v)@S).toarray()
  sc=am/np.sqrt(np.mean(g.diagonal()))
  G+=sc**2*g
  blocks.append((name,S.astype(float),S.T.tocsr().astype(float),P,sc/v))
  print(name,'scale',sc)
 J=la.cho_solve(la.cho_factor(G),np.eye(n))
 rs=np.empty(m)
 for name,h,a,b,O in region:rs[a:b]=cm/np.sqrt(np.mean(1./o[a:b]))
 gr=rm**2+rs**2/o;root=1./np.sqrt(gr)
 Op=[];total=0
 for name,h,a,b,O in region:
  rows=[r for r in E if a<=r[0][0]<b];EE=np.zeros((len(rows),b-a))
  for j,r in enumerate(rows):
   for i,c in r:EE[j,i-a]=c/o[i]
  total+=len(rows)
  Z=nullmap(EE*root[a:b])
  Y=Z*root[a:b,None]
  print('region',name,h,b-a,Y.shape[1])
  assert np.max(abs(EE@Y))<1.e-7
  Op.append(Y@Y.T)
 assert total==len(E)
 def Gr(z):return np.concatenate([L@z[a:b]for L,(_,_,a,b,_) in zip(Op,region)])
 A1=np.zeros((1+len(A)+len(maps),n))
 A2=np.zeros((len(A1),m))
 A1[0]=1;A1[1:len(A)+1]=A
 u=np.zeros(len(A1));u[0]=1
 for l,(key,inds)in enumerate(maps.items(),1+len(A)):
  for x,c in U[key].items():A1[l,x]=c*.1
  A2[l,inds]=-1
 V=J@A1.T;W=Gr(A2.T);H=A1@V+A2@W
 scale=1/np.sqrt(np.maximum(H.diagonal(),1e-20));scale[H.diagonal()<1.e-13]=1
 B=H*scale[:,None]*scale
 l,v=la.eigh(B)
 assert l.min()>-1e-8
 N=l>1e-10
 print('joint',H.shape,N.sum(),l[N].min(),l.max(),time.time()-t0)
 T=v[:,N]*scale[:,None]/np.sqrt(l[N])
 T1=V@T;T2=W@T;dp=T1@(T.T@u);dr=T2@(T.T@u)
 assert max(abs(A1@dp+A2@dr-u))<1e-7
 U1=T1.T.copy();U2=T2.T.copy()
 ps=[(np.array(I).reshape(k,k),np.sqrt(r))for a,h,s,k,I,r in PSD]
 rr=rs/o
 def f(p,r):
  x=[p,rm*r]+[(y*(S@p))[P] for name,S,ST,P,y in blocks]
  b=rr*r
  return x+[h*b[J]for J,h in ps]
 def ft(z):
  p=z[0].copy()
  for X,(name,S,ST,P,y)in zip(z[2:],blocks):
   p+=ST@(y*np.bincount(P.ravel(),weights=X.ravel()))
  r=np.zeros(m)
  for X,(I,h) in zip(z[len(blocks)+2:],ps):
   np.add.at(r,I,h*X)
  return p,z[1]*rm+r*rr
 def proj(z,info=False):
  a,b=ft(z)
  l=U1@a+U2@b
  p=J@a+dp-T1@l;r=Gr(b)+dr-T2@l
  if info:
   print('resid',np.max(abs(A1@p+A2@r-u)),np.linalg.norm(p),np.linalg.norm(r))
  return p,r
 a,b=ft(f(dp,dr))
 assert abs((a@dp+b@dr)-sum((x*x).sum()for x in f(dp,dr)))<1e-8
 p,r=proj(f(dp,dr))
 assert max(np.linalg.norm(p-dp),np.linalg.norm(r-dr))<1e-8
 return f,ft,proj,f(dp,dr)
def clip(x):
 l,q=la.eigh(x,check_finite=False,driver='evd')
 k=np.searchsorted(l,0.)
 if k==0:return x
 if k>len(l)//2:return (q[:,k:]*l[k:])@q[:,k:].T
 a=q[:,:k]
 return x-(a*l[:k])@a.T
def iters(target,k,am=1.,cm=1.,rm=1.,omega=1.6):
 f,ft,proj,z=setup(am,cm,rm)
 t=time.time();k0=0
 if Path(target).exists():
  k0,z=pickle.load(open(target,'rb'))
  print('resuming',k0)
 for j in range(k0+1,k+1):
  p,r=proj(z)
  x=f(p,r)
  y=[2*a-b for a,b in zip(x,z)]
  d=[np.maximum(a,0)-b for a,b in zip(y[:2],x[:2])]+[clip(a)-b for a,b in zip(y[2:],x[2:])]
  z=[a+omega*b for a,b in zip(z,d)]
  if j%100==0 or j in [1,5,10,25,50] or j==k:
   dist=lambda a:np.sqrt(sum(np.vdot(i,i)for i in a))
   v=dist(d)
   q=dist(z)
   print(j,'%.4e %.4e %.4e %.4e norm %.4e p0 %.5g act %d %d time %.2f'%(v,dist(d[:2]),dist(d[2:6]),dist(d[6:]),q,p[0],(p>1e-7).sum(),(r>1e-7).sum(),time.time()-t),flush=True)
   if j%500==0 or j==k:
    pickle.dump((j,z),open(target+'.tmp','wb'))
    Path(target+'.tmp').replace(target)
    np.savez(target+'.npz',p=p,r=r)
   if v<1.e-10:break
if __name__=='__main__':iters(sys.argv[1],int(sys.argv[2]),*map(float,sys.argv[3:]))

