import numpy as np
from itertools import product,permutations,combinations,combinations_with_replacement
from functools import cache
from collections import defaultdict
from nocat import trans
@cache
def ht(t,i,j,r):
 a,b=i,j;neg=False
 if 2*i>t:a=t-i;neg=not neg
 if 2*j>t:b=t-j;neg=not neg
 out=[]
 for k in range(max(0,i+j-t),min(i,j)+1):
  l=k
  if 2*i>t:l=j-l
  if 2*j>t:l=a-l
  out.append((k,trans(t,a,b)[1][r,l]*(-1 if neg and r%2 else 1)))
 return out

def add(P,L,types='BEU',side=3,measures=(3,6),orbits=0):
 h=P.h;s=h-side;sy=P.sy
 def kinds(a):
  return [p for p in types if a in P.v and (a==3 or p!='E')]
 rows=[(0,'P',0)]+[(a,p,i)for a in measures for i in range(max(0,a-s),min(a,side)+1) if 2*a<h or (2*a==h and 2*i>=side) for p in kinds(a)]
 positions={u:i for i,u in enumerate(rows)}
 o=rows[0]
 product3={}
 @cache
 def pair(A,B,z):
  a,p=A;b,q=B
  if a*b:return P.x(a,b,z,p,q)
  if a:return P.mean(a,p)
  if b:return P.mean(b,q)
  return P.p
 T=(side,'B')
 @cache
 def value(u,v,l,k):
  a,p,i=u;b,q,j=v
  A=(a,p);B=(b,q);z=k+l
  if not a:return pair(T,B,j)
  if not b:return pair(T,A,i)
  if i==a==side or (2*side==h and a==side and i==0):return pair(A,B,z)
  if j==b==side or (2*side==h and b==side and j==0):return pair(A,B,z)
  if a==b and (a==z or 2*a==h and not z):
   if p=='B':return pair(T,B,j)
   if q=='B':return pair(T,A,i)
  # canonicalize three coloured sets and any complement-symmetric half set
  trip=(T,A,B)
  good=sorted(trip);orders=[a0 for a0 in permutations(range(3)) if [trip[i0]for i0 in a0]==good]
  rep=(h+1,)*4
  for flip in product(*[range(1+int(2*u0==h))for u0,v0 in trip]):
   xs=[side,a,b];edges=[[side,i,j],[i,a,z],[j,z,b]];y=l
   for n,f in enumerate(flip):
    if not f:continue
    r=(n+1)%3;t=(n+2)%3
    y=edges[r][t]-y
    for c in (r,t):edges[n][c]=edges[c][n]=xs[c]-edges[n][c]
   for r,t,j0 in orders:rep=min(rep,(edges[r][t],edges[r][j0],edges[t][j0],y))
  key=(*good,*rep)
  if key not in product3:product3[key]=sy.var(('three',h,side,*key))
  return product3[key]
 @cache
 def good(u,v,l,k):return pair(u[:2],v[:2],l+k)-value(u,v,l,k)
 def arm(u):
  a,p,i=u
  if not a:return np.eye(7)[0]
  if a==3 and i==0:return np.eye(7)[dict(E=1,B=4,U=6)[p]]
  if a==6 and i==3:return np.eye(7)[5]if p=='B'else np.eye(7)[3]-np.eye(7)[6]
 def possible(u,r,t):
  a,p,i=u;j=a-i
  return r<=min(i,side-i)and t<=min(j,s-j)and not (a*2==h and i*2==side and (r+t)%2)
 for r in range(side//2+1):
  for t in range(min(max(P.v),s//2)+1):
   take=[u for u in rows if possible(u,r,t)]
   if not take:continue
   def get(u,v,fn):
    a,p,i=u;b,q,j=v
    return sum(d*e*fn(u,v,l,k)for l,d in ht(side,i,j,r)for k,e in ht(s,a-i,b-j,t))
   B=np.array([[get(u,v,value)for v in take]for u in take])
   F=np.array([[get(u,v,good)for v in take]for u in take])
   sy.psd.append((('triIn',h,side,r,t),B))
   sy.psd.append((('triOut',h,side,r,t),F))
   if r==0 and side==3 and t<=3 and hasattr(L,'arms'):
    for i,u in enumerate(take):
     a=arm(u)
     if a is None:continue
     for j,v in enumerate(take[:i+1]):
      b=arm(v)
      if b is not None:sy.eq.append(F[i,j]-np.einsum("i,j,ijk->k",a,b,L.arms[t]))
 for h1,u in enumerate(rows[1:],1):
  a,p,i=u
  if p!='B':continue
  for v in rows[1:h1+1]:
   b,q,j=v
   if q!='B':continue
   for l in range(max(0,i+j-side),min(i,j)+1):
    for k in range(max(0,a-i+b-j-s),min(a-i,b-j)+1):
     for fn in (value,good):
      def z(p,q):
       return fn((a,p,i)if p else o,(b,q,j)if q else o,l if p and q else 0,k if p and q else 0)
      d=z('B','B');y=z('B',None);w=z(None,'B')
      sy.ge.extend((d,y-d,w-d,z(None,None)-y-w+d))
      if 'U'in types:
       x=z('U','B');v0=z('B','U');z2=z('U','U')
       sy.ge.extend((x-d,v0-d,z('U',None)-x-y+d,z(None,'U')-v0-w+d,z2-x-v0+d))
      if 'E'in types:
       if a==3:sy.ge.extend((z('E','B'),z('E',None)-z('E','B')))
       if b==3:sy.ge.extend((z('B','E'),z(None,'E')-z('B','E')))
       if a==3 and b==3:sy.ge.append(z('E','E'))
       if 'U'in types:
        if a==3:sy.ge.extend((z('E','U')-z('E','B'),z2-z('E','U')-x+z('E','B')))
        if b==3:sy.ge.extend((z('U','E')-z('B','E'),z2-z('U','E')-v0+z('B','E')))
 if orbits and h<=15 and h%3==0:
  q=h//3
  reps=sorted((a,b,z)for a in range(4)for b in range(4)for z in range(max(0,a+b-3),min(a,b)+1))
  cases=set()
  def rec(l,n,p,t,a):
   if len(l)==q:
    if t==side and a in measures and a<=h//2:yield l
    return
   for j in range(n,len(reps)):
    x,y,z=reps[j]
    if x+t<=side and a+y<=h//2:yield from rec(l+[reps[j]],j,p+z,t+x,a+y)
  for L0 in rec([],0,0,0,0):
   a=sum(u[1]for u in L0);i=sum(u[2]for u in L0)
   D=defaultdict(float)
   for k in range(1,q//2+1):
    for sub in combinations(L0,k):
     m,n,l=map(sum,zip(*sub));D[3*k,m,n,l]+=.5 if 2*k==q else 1.
   sig=(a,i,*sorted(D.items()))
   if sig in cases:continue
   cases.add(sig)
   for fn in (value,good):
    def sl(p):
     u=(a,p,i)if p else o
     return sum(c*fn(u,(b,'B',m),l if p else 0,n-l if p else 0)for (b,m,n,l),c in D.items())-fn(u,o,0,0)
    d=sl('B');sy.ge.extend((d,sl(None)-d))
    if 'U'in types:sy.ge.append(sl('U')-d)
    if a==3 and 'E'in types:sy.ge.append(sl('E'))
 print('tri',h,types,len(product3),len(sy.ge),flush=True)
 value.cache_clear();good.cache_clear();pair.cache_clear()

