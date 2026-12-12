from nocat import trans
from functools import cache
from itertools import product
import numpy as np
def newM(L,typ,cap=9):
 from bankM import adjust
 n=L.n;t=(n-L.h)//3;sy=L.sy;h=L.h
 L.mx={};L.N={};L.mc={}
 for r in range(max(L.v)+1):
  ix=L.idx.get(r,{})
  cols=[k for k in ix]+[(a,'M')for a in L.v if r<=a<=cap and (a*2!=h or r%2)]
  L.mx[r]=dict(zip(cols,range(len(cols))))
  a=len(ix);b=len(cols)
  if a==b:
   L.N[r]=L.H.get(r);continue
  G=np.zeros((b,b,len(sy.one)))
  if a:G[:a,:a]=L.H[r]
  for k in range(a,b):
   for i in range(k+1):G[k,i]=G[i,k]=sy.var(('mx',h,r,k,i))
  L.N[r]=G
  sy.psd.append(((h,r,'Mx'),G))
  raw=[k for k in cols if k[1]!='B']
  idx=[L.mx[r][k]for k in raw]
  K=adjust(n,h,typ,raw,r,None,None,False)
  sy.psd.append(((h,r,'Mex'),K[:,:,None]*sy.one-G[idx][:,idx]))
 def ent(r,a,p,b,q):
  if not a and r or not b and r:return L.zero
  x=L.mx[r].get((a,p));y=L.mx[r].get((b,q))
  return L.N[r][x,y] if x!=None and y!=None else L.zero
 L.ent=ent
 @cache
 def x(a,p,b,q,l):
  if not a or not b:return ent(0,a,p,b,q)
  return sum(v*ent(r,a,p,b,q)for r,v in enumerate(trans(h,a,b)[0][l]))
 L.xM=x
 for a in L.v:
  if a>cap:continue
  E=int(a==3)
  sy.eq.append(x(a,'B',a,'M',a)-x(0,'P',a,'M',0))
  for b in L.v:
   for l in range(min(a,b)+1):
    def mn(p,sg):
     e=x(a,'E',b,p,l)*E
     return x(a,'U',b,p,l)+sg*x(a,'M',b,p,l)-(1+sg)*e
    for s in (-1,1):
     o=x(0,'P',a,'U',0)+s*x(0,'P',a,'M',0)-(1+s)*E*x(0,'P',a,'E',0)
     y=mn('B',s);z=mn('U',s)
     sy.ge.extend((y,o-y,z-y))
     if b==3:sy.ge.extend((mn('E',s),z-mn('E',s)))
     if b<=cap and a<=b:
      for j in (-1,1):sy.ge.append(z+j*mn('M',s)-(1+j)*int(b==3)*mn('E',s))
def armM(P,L):
 h=P.h;sy=L.sy;t=(P.n-h)//3
 if not hasattr(L,'arms'):return
 # add the centred count row to the random exterior comparison at the child
 for r,q in enumerate(L.arms):
  c=[(0,'P'),(3,'E'),(3,'B'),(3,'U')]
  m=np.array([L.ent(r,3,'M',a,p)for a,p in c])
  u=2*q[6]-q[3]
  sy.eq.extend(u[:4]-m)
  w=L.ent(r,3,'M',3,'M')
  y=np.zeros((8,8,len(sy.one)));y[:7,:7]=q;y[7,7]=w
  y[7,:4]=y[:4,7]=m
  y[7,6]=y[6,7]=(w+m[3])/2
  for i in (4,5):
   if r%2 or L.h!=6:
    y[7,i]=y[i,7]=sy.var(('mv',h,r,i))
  subset=[i for i,k in enumerate(c)if k in L.idx[r]]+[4,5,6]+([7]if r%2 or L.h!=6 else [])
  sy.psd.append(((h,r,'armM'),y[subset][:,subset]))
def connectM(P,L):
 h=P.h;sy=P.sy;t=(P.n-h)//3
 def eligible(a):return not a or min(a+3,h-3-a) in P.v
 def arms(a,p):
  if not a:return [(0,'P',0,False,1)]
  u=[]
  for k in range(1 if p=='E'else 2):
   b=a+3*k;c=b*2>h;z=h-b if c else b
   if p=='M':
    u.extend(((z,p,k,c,(-1 if c else 1)*t/(t+1)),(z,'U',k,c,(1-2*k)/(t+1))))
   else:u.append((z,p,k,c,1))
  return u
 def w(a,p,b,q,l):
  W=P.zero
  for i,m,d,c,r in arms(a,p):
   for j,u,e,f,s in arms(b,q):
    z=l+3*d*e
    if c:z=b+3*e-z
    if f:z=i-z
    W=W+r*s*P.xM(i,m,j,u,z)
  return W
 def one(k,a,p):
  return sum(r*P.xM(3,k,i,m,3*(1-d if c else d))for i,m,d,c,r in arms(a,p))
 for a in L.v:
  if a*2!=L.h and eligible(a):sy.eq.append(L.xM(0,'P',a,'M',0)-w(0,'P',a,'M',0)+one('B',a,'M'))
 for r,ix in L.mx.items():
  cols=[z for z in ix if z[1]!='B'and eligible(z[0])]
  if not any(x[1]=='M'for x in cols):continue
  def entry(a,p,b,q):
   raw=w(a,p,b,q,0)if not a*b else sum(v*w(a,p,b,q,l)for l,v in enumerate(trans(L.h,a,b)[1][r]))
   return raw-L.ent(r,a,p,b,q)
  B=[[entry(*u,*v)for v in cols]for u in cols]
  if not r:
   o=[one('U',*u)for u in cols]
   B=[u+[q]for u,q in zip(B,o)]+[o+[P.x(3,3,3,'U','U')]]
  sy.psd.append(((h,r,'Mxlink'),np.array(B)))

