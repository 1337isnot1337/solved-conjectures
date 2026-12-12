from pfull import *
import scipy.optimize as so
from scipy import sparse as sp
import numpy as np
from time import process_time
import sys
def star(T):return tuple((sum(v[0]for v,r in T)-3,1+sum(v[1]for v,r in T),sum(v[2]for v,r in T)))
def cover(state,t):
 a=[1]+[0]*t
 for x,_,_ in state:
  for i in range(t,x-1,-1):a[i]+=a[i-x]
 return a[t]
def solve(n,stop=6,lp=1):
 D=load(n)
 cols={};vals=[];rr=[];cc=[];xx=[];b=[];sign=[]
 def col(u):
  return cols.setdefault(u,len(cols))
 def row(t,r=0,eq=True):
  for i,v in t:
   if v:rr.append(len(b));cc.append(col(i));xx.append(float(v))
  b.append(r);sign.append(eq)
 row([(n,1)],1)
 for h,L in D.items():
  if h<stop:break
  row([(s,1)for s in L]+[(h,-n)])
  row([(s,s.count((2,0,0)))for s in L]+[(h,-comb(h,2))])
  row([(s,s.count((1,0,1)))for s in L]+[(h,-h)])
  H=comb(h,3)
  if h==stop:
   row([(h,1),(h-3,-1)]+[(s,-cover(s,3)/H)for s in L],0,False)
   break
  acc=defaultdict(list);loops=[];z=[]
  for s in L:
   for t,y,w in branches(s):
    if not y:continue
    k=(s,t)
    row([(k,1),(s,-w/H)],0,False)
    acc[y,star(t)].append((k,1))
    if ((2,0,0),2) in t:loops.append((k,1))
    if ((1,0,1),1) in t:z.append((k,1))
  for y in D[h-3]:
   for r,j in Counter(y).items():
    if r[1]:
     assert (y,r)in acc
     row(acc[y,r]+[(y,-j*r[1]*3/(n-h+3))])
  row(loops+[(h-3,-3)])
  row(z+[(h-3,-3)])
  row([(h,1),(h-3,-1)]+[(s,-cover(s,3)/H)for s in L],0,False)
 m=len(cols)
 A=sp.coo_matrix((xx,(rr,cc)),shape=(len(b),m)).tocsr()
 b,eq=np.asarray(b),np.asarray(sign)
 c=np.zeros(m);c[cols[stop-3]]=1
 print('size',A.shape,A.nnz,process_time(),flush=True)
 o=so.linprog(c,A[~eq],b[~eq],A[eq],b[eq],method='highs-ipm'if lp else 'highs-ds',options={'threads':1,'run_crossover':'off','time_limit':1200})
 print(o.status,o.fun,process_time(),flush=True)
 if not o.status:
  w=lambda s:o.x[cols[s]]
  for h,L in D.items():
   if h<stop:break
   M=sum(w(s)*cover(s,3)/comb(h,3)for s in L)
   print(h,round(w(h),6),'next',round(w(h-3),6),'U',round(M,6),'ratio',round(M/max(w(h),1e-8),6))
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
