from five import *
from functools import reduce
from math import gcd
from scipy.optimize import linear_sum_assignment
V=list(I.combinations(range(5),2))
def d(a,b):
 return np.array([int({a,b}==set(e)) for e in V])
M=[d(a,b)+d(b,c)-d(a,c) for a,c in V for b in range(5) if b!=a and b!=c]
# only essential planes
U=[d(a,c)+d(b,v)-d(b,c)-d(a,v) for (a,b),(c,v) in I.combinations(E,2) if len(set([a,b,c,v]))==4]
def generate():
 for s in I.chain(I.combinations(range(5),1),I.combinations(range(5),2)):
  yield tuple(int((a in s)!=(b in s)) for a,b in V)
 for s in I.combinations(range(5),2):
  yield tuple(1+int((a in s)==(b in s)) for a,b in V)
def refine(M,U):
 chambers={frozenset(generate())}
 for h in U:
  rays=set().union(*chambers)
  vals={z:int(h@z) for z in rays}
  act={z:sum((1<<i) for i,m in enumerate(np.array(M)@z) if m==0) for z in rays}
  new=set()
  for r in chambers:
   p={v for v in r if vals[v]>0};q={v for v in r if vals[v]<0}
   if not p or not q:new.add(r);continue
   zeros=set(r)-p-q
   for v,w in I.product(p,q):
    common=act[v]&act[w]
    if common.bit_count()<8 or any(t!=v and t!=w and act[t]&common==common for t in r):continue
    y=[vals[v]*b-vals[w]*a for a,b in zip(v,w)];g=reduce(gcd,y);zeros.add(tuple(x//g for x in y))
   new.add(frozenset(p|zeros));new.add(frozenset(q|zeros))
  M.append(h)
  chambers=new
  print('chambers/rays',len(chambers),len(set().union(*chambers)),flush=True)
 return sorted(set().union(*chambers))
def getcost(z):
 x=np.array(E);d=np.zeros((5,5),int)
 for (a,b),v in zip(V,z):d[a,b]=d[b,a]=v
 aa=d[x[:,0,None],x[:,0]]+d[x[:,1,None],x[:,1]]; bb=d[x[:,0,None],x[:,1]]+d[x[:,1,None],x[:,0]]
 return np.minimum(aa,bb)
def test(z,w):
 f=getcost(z)
 l=np.repeat(range(9),w)
 t=l[linear_sum_assignment(-f[l[:,None],l])[1]]
 val=f[l,t].sum()-2*np.dot(w,z[1:])
 return val,list(zip(l,t))
if __name__=='__main__':
 rays=refine(M.copy(),U)
 np.savetxt('rays.txt',np.array(rays),fmt='%d')
 for w in ([2]*6+[1]*3,[1]*9,[1]*6+[2]*3):
  res=[(test(z,w),z) for z in rays]
  print('test',w,len(res),sum(a>0 for (a,_),z in res),sum(a==0 for (a,_),z in res),max(res),flush=True)
