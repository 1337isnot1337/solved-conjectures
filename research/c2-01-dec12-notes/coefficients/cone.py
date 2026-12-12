from collections import defaultdict
from functools import lru_cache
from math import comb
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
@lru_cache(None)
def parts(n,a=1):
 if n==0:return ((),)
 return tuple((i,)+v for i in range(a,n+1) for v in parts(n-i,i))
def plus(*args):
 c=defaultdict(int)
 for a,b in args:
  for k,x in b.items():c[k]+=a*x
 return {k:x for k,x in c.items() if x}
def mul(p,q):
 c=defaultdict(int)
 for u,x in p.items():
  for v,y in q.items():c[tuple(sorted(u+v))]+=x*y
 return dict(c)
one={():1}
@lru_cache(None)
def power(p,m):
 if m==0:return one
 out={}
 for t in parts(m):
  if p>=0 and len(t)>p:continue
  u=p
  a=1
  for j in set(t):
   h=t.count(j)
   a*=comb(u,h) if u>=0 else (-1)**h*comb(h-u-1,h)
   u-=h
  if a:out[t]=a
 return out
def scale(p,a,b=1):
 assert all((a*x)%b==0 for x in p.values())
 return {k:(a*x)//b for k,x in p.items() if x}
@lru_cache(None)
def D(q,k=1):return scale(power(-q,q-k),k*(-1)**(q-k),q)
@lru_cache(None)
def Q(m):return scale(power(1-m,m),(-1)**m,m-1) if m>1 else power(1,1)
@lru_cache(None)
def J(p,n,k=1):
 return plus(*[((-1)**(p-q),mul(D(q,k),power(q,n-q)))for q in range(k,p+1)])
def koebe(g):return sum(x*np.prod([j+1 for j in t],dtype=object) for t,x in g.items())
@lru_cache(None)
def gens(d,p,extras):
 out=[(f'a{d+1}',power(1,d))]
 if d>=2 and 'Q' in extras:out.append((f'Q{d}',Q(d)))
 if d>=2 and 'D' in extras:out.append((f'D{d+1}',D(d+1)))
 for q in range(2,min(p-1,d)+1):
  out.append((f'J{q}.{d+1}',J(q,d+1)))
 for k in range(2,p+1):
  if 'K' not in extras:break
  for q in range(k+1,min(p,k+d)+1):
   out.append((f'J{q}.{d+k}.{k}',J(q,d+k,k)))
 if 'S' in extras and d in [2,3]:out.append((f'S{d+1}',plus((1,mul(power(1,1),power(2,d-1))),(-d,power(1,d)))))
 return out
def products(n,p,extras,a=1,label=""):
 if n==0:
  yield (),one
 for d in range(a,n+1):
  for name,val in gens(d,p,extras):
   if d==a and name<label:continue
   for lab,r in products(n-d,p,extras,d,name):
    yield (name,)+lab,mul(r,val)
def solve(p,n,extras='DQ',verbose=False):
 basis={t:i for i,t in enumerate(parts(n-1))}
 y=J(p,n)
 rows=[];cols=[];vals=[];names=[]
 for lab,prod in products(n-1,p,extras):
  for t,x in prod.items():
   rows.append(basis[t]);cols.append(len(names));vals.append(x)
  names.append('*'.join(lab))
 A=coo_matrix((vals,(rows,cols)),shape=(len(basis),len(names)))
 b=np.array([y.get(t,0) for t in basis])
 res=linprog(np.ones(len(names)),A_eq=A,b_eq=b,method='highs',options={'threads':1})
 if verbose:
  print(p,n,res.status,A.shape)
  if res.status==0:
   print(' + '.join(f'{v:.5g}*{name}' for v,name in zip(res.x,names) if v>1e-6))
 return res.status
if __name__=="__main__":
 import sys,warnings
 warnings.filterwarnings('ignore')
 ex=sys.argv[1]
 M=int(sys.argv[2])
 for n in range(5,M+1):
  print(n,[solve(p,n,ex) for p in range(3,n-1)],flush=True)
