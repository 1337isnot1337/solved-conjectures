from init import *
import scipy.sparse as sp,scipy.optimize as so
from collections import defaultdict
C=comb
reps,rev=pickle.load(open('pairs','rb'))
base=[tuple(canonical(*t))for t in types]
q={m:costs(m)for p in reps for m in p}
vals=[sorted(set(map(int,q[m]))) for m in base]
st=[(i,v)for i,row in enumerate(vals)for v in row]
def ncol(h,x,t=0):
 d=6+x-h-2*t
 return [6-h-t,h,t,x,9-x-d,d]
def states(ns):
 def rows(i):
  if i==len(ns):yield ();return
  n=ns[i];w=vals[i]
  table=[]
  def r(k,s):
   if k==1:yield (s,);return
   for a in range(s+1):
    for v in r(k-1,s-a):yield (a,)+v
  for u in r(len(w),n):table.append(u)
  for v in rows(i+1):
   for u in table:yield u+v
 yield from rows(0)
def edgecat(m,e):
 match=set(sum(m,()))
 rootpair=m[0][1] if m[0][0]==0 else -1
 def key(u):
  if not u:return 0
  if u==rootpair:return 1
  return 2 if u in match else 3
 return tuple(sorted(map(key,e)))
def relations(ns):
 R=defaultdict(Counter);d=Counter();cnt=len(reps)
 for l,((m,n),u)in enumerate(zip(reps,rev)):
  a,b=kind(m),kind(n)
  if l<u:
   R['rev',l][l]=1;R['rev',l][u]=-1
  R['type',a,b][l]=1;d['type',a,b]=ns[a]*(ns[b]-(a==b))
  for e in n:R['edge',a,edgecat(m,e)][l]+=1
 for a,m in enumerate(base):
  for e in it.combinations(range(10),2):
   if e not in m:d['edge',a,edgecat(m,e)]+=ns[a]
 return [(k,v,d[k])for k,v in R.items()]
def solve(h,x,t=0):
 ns=ncol(h,x,t)
 active=[i for i,p in enumerate(st)if ns[p[0]]]
 X=np.array(list(states(ns)),dtype=np.int32)[:,active]
 keys=[st[i]for i in active]
 K=len(reps)
 def hist(m,n):
  a=kind(m);b=kind(n)
  w=np.array([(q[m]==i) if a==k else np.zeros(280,bool)for k,i in keys],int)
  v=np.array([(q[n]==i) if b==k else np.zeros(280,bool)for k,i in keys],int)
  return w@v.T
 z=np.stack([hist(m,n)for m,n in reps])
 eq=relations(ns)
 E=np.array([[p.get(i,0)for i in range(K)]for _,p,d in eq]);b=[v for _,p,v in eq]
 V=[];Y=[]
 for i,j in it.combinations_with_replacement(range(len(keys)),2):
  V.append(z[:,i,j]/280);Y.append(-X[:,i]*(X[:,j]-(i==j)))
 XR=np.array(Y)
 M=sp.bmat([[sp.csr_matrix(E),None],[sp.csr_matrix(V),sp.csr_matrix(XR)]],format='csr')
 r=np.r_[b,np.zeros(len(Y))]
 obj=np.r_[np.zeros(K),np.maximum(0,10-h-2*t-X@np.array([99 if i<0 else i for _,i in keys]))]
 res=so.linprog(obj,A_eq=M,b_eq=r)
 print(h,x,t,len(X),res.fun,flush=True)
 if res.x is not None:
  U=res.x[K:]
  print(np.round(np.bincount(X@np.array([int(i<0)for _,i in keys]),weights=U,minlength=5),3))
 return res
if __name__=='__main__':
 import sys
 for a in sys.argv[1:]: solve(*map(int,a))
