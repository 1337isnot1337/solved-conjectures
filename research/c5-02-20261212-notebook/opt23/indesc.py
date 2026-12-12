from palette import *
import functools
def profiles(r,x,ids):
 return flags(range(r),[x],ids)
def context(r,key,ids,mm=.08):
 # x root class to optimize after assignment of other classes
 x=r
 u=profiles(r,x,ids)
 vals=np.unique(u);n=len(vals)
 p=E(x,x+1)[ids]
 den=np.bincount(c[ids],weights=(p/2-mm),minlength=D)/w
 H=mat(np.searchsorted(vals,u)*n+np.searchsorted(vals,profiles(r,x+1,ids)),ids,p,n*n)
 k=(N-2-r)//2
 dx=E(x,x+1)[ids]
 i=ff(x+1,range(x+2,x+2+k),ids)
 j=ff(x+1,range(x+2+k,x+2+2*k),ids)
 v=np.searchsorted(vals,profiles(r,x+1,ids))
 parts=[]
 for l,t in enumerate(vals):
  ii=np.nonzero((u==t)&(dx==1))[0]
  if len(ii)==0:parts.append(None);continue
  s,idx=np.unique(i[ii],return_inverse=True)
  ix=np.searchsorted(s,j[ii])
  assert np.all(s[ix]==j[ii])
  q=len(s)
  Q=mat(idx*q+ix,ids[ii],1,q*q)
  V=mat(idx*n+v[ii],ids[ii],1,q*n)
  parts.append((Q,V,q,s))
 M=~(np.eye(n,dtype=bool))
 for i0,s0 in enumerate(vals):
  for j0,s1 in enumerate(vals):
   if s0%3==s1%3 or (s0//3)&(s1//3):M[i0,j0]=False
 indef=[]
 for mask in range(1,1<<n):
  I=np.nonzero((mask>>np.arange(n))&1)[0]
  if np.any(M[np.ix_(I,I)]):continue
  U=np.nonzero(1-((mask>>np.arange(n))&1))[0]
  # maximal I enough, since one can use the original signs
  if np.any(M[np.ix_(I,U)].sum(axis=0)==0):continue
  a=np.zeros((1<<max(0,len(U)-1),n))
  a[:,U]=1.-2.*((np.arange(len(a))[:,None]>>np.arange(len(U))[None,:])&1)
  indef.append((I,a))
 return den,H,n,parts,indef,(r,key,vals)
def make(mm=.08):
 return [context(r,key,ids,mm) for r in (0,1,2) for key,ids in rooted(r)]
def separate(ctx,x,verbose=False):
 for z,(den,H,n,parts,indef,desc) in enumerate(ctx):
  h=(H@x).reshape(n,n)
  C=[]
  for block in parts:
   if block is None:C.append((np.zeros((n,n)),None));continue
   Q,V,q,_=block
   Q0=(Q@x).reshape(q,q)
   V0=(V@x).reshape(q,n)
   e,b=np.linalg.eigh(Q0)
   if e[0]<-1.e-11 and verbose:note('indefinite',e[0])
   Y=(b*(1./np.maximum(e,max(e[-1]*1.e-8,1.e-13))))@(b.T@V0)
   if np.max(np.abs(Y))>1e3:Y=Y*(1e3/np.max(np.abs(Y)))
   C.append((Y.T@(2*V0-Q0@Y),Y))
  xi=0
  for I,A in indef:
   obj=den@x+0.5*((A@h)*A).sum(1)
   for t in I:obj-=np.maximum(np.abs(A@h[t]),((A@C[t][0])*A).sum(1))
   xi=min(xi,obj.min())
   for i0 in np.argsort(obj)[:6]:
    if obj[i0]>=-1.e-12:break
    a=A[i0];s=a.copy()
    row=den.copy(); opt=[]
    for t in I:
     if C[t][1] is None:continue
     if abs(a@h[t])>=a@C[t][0]@a:
      s[t]=-np.sign(a@h[t]);continue
     Y=C[t][1]@a
     Q,V,q,types=parts[t]
     opt.append((int(desc[2][t]),types,Y))
     row+=np.outer(Y,Y).ravel()@Q-2*np.outer(Y,a).ravel()@V
    row+=.5*(np.outer(s,s).ravel()@H)
    assert abs(row@x-obj[i0])<1.e-9,(row@x,obj[i0])
    yield row,("adaptive",*desc,s,opt)
  if verbose:note('context',z,'n',n,'violation',xi,'rel',xi/max(h.sum(),1.e-14))
if __name__=='__main__':
 import sys
 ctx=make()
 note('built',[(n,len(I)) for a,h,n,p,I in ctx])
 x=np.load(sys.argv[1])
 a=list(separate(ctx,x,True))
 note('number',len(a))

