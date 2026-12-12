import scipy.optimize as opt
import numpy as np
from math import comb
import itertools,sys,warnings
warnings.filterwarnings('ignore',category=opt.OptimizeWarning)
def data(M,D):
 a0=[1];rows=[]
 for b in range((D+1)//2):
  coeff=a0
  for a in range(D-2*b):
   total=0;tail=[]
   for z in reversed(coeff):total+=z;tail.append(total)
   for c in range(3):
    for f in range(0,min((D-1-a-2*b-c)//3+1,a-c)):
     d=a+2*b+3*f+c
     p=tail[a+b-1-(d-2*f)//2]/total
     if f<M and b+f<M and a+b+f<=M or a+b+f>=M and a+b+f<=M+8 or a+b+f>M+8:rows.append((c,d,p,a,b,f))
   coeff=[2*x+y for x,y in zip(coeff+[0],[0]+coeff)]
  a0=[x+2*y for x,y in zip(a0+[0],[0]+a0)]
 for c in range(3):
  for d in range(c,D):rows.append((c,d,0,0,(d-c)%3,(d-c)//3))
  rows.append((c,D,(8/9)**(D/2),0,0,M))
 R=np.arange(M);rows.sort()
 c,d,p,a,b,f=np.array(rows).T[:,:,None]
 q=np.minimum(np.minimum(3*R,2*R+f),np.minimum(R+b+2*f,d-c))
 q[d[:,0]==D]=3*R
 print('profiles',len(q),flush=True)
 idx=(c*(D+1)+d).ravel().astype(int)
 st=np.flatnonzero(np.r_[1,np.diff(idx)])
 return idx,st,q,p.ravel(),rows
def optimize(M=16,D=65,delta=0):
 idx,st,q,p,rows=data(M,D)
 G=np.zeros(M)
 A=[];B=[]
 triples=list(itertools.permutations(range(3)))+[(1,1,1)]
 def sep(G):
  vprev=np.zeros(D+1);vprev[:delta]=-10000
  back=[]
  for i in range(M):
   score=q[:,i:]@G[i:]+p-3*i*G[i:].sum()
   z=np.maximum.reduceat(score,st)
   V=np.full(3*(D+1),-10000.);V[idx[st]]=z;V=V.reshape(3,-1)
   o=np.where(score==V.ravel()[idx],np.arange(len(idx)),len(idx)+1)
   sel=np.zeros(3*(D+1),int);sel[idx[st]]=np.minimum.reduceat(o,st);sel=sel.reshape(3,-1)
   r=np.arange(D+1)
   def running(u):
    x=np.maximum.accumulate(u)
    return x,np.maximum.accumulate(np.where(u==x,r,0))
   perm=np.full((7,D+1),-1e6)
   path=[None]*7
   for j,(c0,c1,c2) in enumerate(triples):
    v0=vprev+V[c0];v0[:(3*i+1)//2]=-100000.
    v0,h0=running(v0)
    v1=v0+V[c1];v1[:(3*i+2)//2]=-100000.
    v1,h1=running(v1)
    v2=v1+V[c2];v2[:(3*i+3)//2]=-100000.
    perm[j]=v2
    path[j]=np.vstack([h0[h1],sel[c0,h0[h1]],sel[c1,h1],sel[c2]])
   h=perm.argmax(axis=0)
   vprev,j0=running(perm.max(axis=0))
   back.append(np.array([path[j][:,k]for j,k in zip(h[j0],j0)]))
  d=D;g=np.zeros(M);y=0;opt_rows=[]
  for i in range(M-1,-1,-1):
   d,*r=back[i][d];y+=p[r].sum();g[i:]+=(q[r,i:]-3*i).sum(axis=0);opt_rows.append([rows[k]for k in r])
  assert abs(G@g+y-vprev[-1])<1e-7
  return vprev[-1],g,y,opt_rows[::-1]
 best=1000;lb=0.
 for j in range(210):
  val,g,y,orig=sep(G)
  if val<best:best=val;res=(G,orig)
  if j%20==0:print(j,lb,best,flush=True)
  if best-lb<.0002:break
  A.append([*g,-1]);B.append(-y)
  s=opt.linprog([0]*M+[1],A,B,options={'threads':1})
  lb=s.fun;G=s.x[:-1]
 print('opt',M,delta,lb,best,res[0],flush=True)
 for i,group in enumerate(res[1]):print(i,[(c,d,round(p,3),a,b,f)for c,d,p,a,b,f in group])
if __name__=='__main__':
 optimize(*map(int,sys.argv[1:]))
