import itertools as it
import numpy as np
from math import comb
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
from collections import defaultdict
def upper(n=39,T=9,U=6,u=8,cap=1,verbose=1):
 m=comb(n,2)
 def maxk(t):return min(cap*comb(t,3),comb(t,2))
 y=[];D=0
 def nxt():
  nonlocal D
  i=D;D+=1;return i
 y={ (t,k):nxt() for t in range(2,T+1)for k in range(maxk(t)+1)}
 f={}
 for t in range(2,T):
  for k in range(maxk(t)+1):
   for d in range(min(maxk(t+1)-k,cap*comb(t,2),3*t//2,3*(comb(t,2)-k))+1):
    f[t,k,d]=nxt()
 eq=[];le=[]
 def sumrow(vals):
  a=defaultdict(float)
  for i,x in vals:a[i]+=x
  return a
 def add(rows,vals,b=0):rows.append((sumrow(vals),b))
 add(eq,[(y[2,0],1)],1)
 for t in range(2,T):
  for k in range(maxk(t)+1):
   v=y[t,k];idx=[(z,d)for (s,b,d),z in f.items()if (s,b)==(t,k)]
   add(eq,[(i,1)for i,d in idx]+[(v,-1)])
   add(eq,idx+[(v,-3*(comb(t,2)-k)/(n-t))])
  for b in range(maxk(t+1)+1):
   v=y[t+1,b];idx=[(z,d)for (s,k,d),z in f.items()if (s,k+d)==(t,b)]
   add(eq,[(i,1)for i,d in idx]+[(v,-1)])
   add(eq,idx+[(v,-3*b/(t+1))])
   if not b:continue
   w=next(i for i in range(3,t+2)if maxk(i)>=b)
   add(le,[(i,t+1)for i,d in idx if d==0]+[(v,w-t-1)])
   for d0 in {1,2,3,4,5,6,7,8,9}:
    # The number of incidences on r vertices is <= b+3*C(r,2)
    M=max(min(3*b,b+3*comb(r,2),2*b+cap*comb(r,3),r*min(b,3*t//2))-d0*r for r in range(t+2))
    add(le,[(i,(t+1)*(d-d0))for i,d in idx if d>d0]+[(v,-M)])
   if cap==1:
    add(le,[(i,(t+1)*comb(d,2))for i,d in idx]+[(v,-2*comb(b,2))])
   if cap==1 and b>=2:
    # at most two vertices common to b distinct triples
    add(le,[(i,t+1)for i,d in idx if d==b]+[(v,-(1 if b>=4 else 2))])
 from itertools import combinations_with_replacement
 def addstats(acc,key,i,k=1):acc[key].append((i,k))
 for t in range(2,T-1):
  if t>U:continue
  hist={};left=defaultdict(list);right=defaultdict(list)
  for k in range(maxk(t)+1):
   for i,j in combinations_with_replacement((d for d in range(3*t//2+1)if (t,k,d)in f),2):
    for e in range(min(3,t*cap,3*t-2*i,3*t-2*j)+1):
     if (t+1,k+i,j+e)not in f or (t+1,k+j,i+e)not in f:continue
     if i+j+e>maxk(t+2)-k:continue
     w=nxt()
     if k+i+j+e<=6:hist[k+i+j+e,100*(i+e)+10*(j+e)+e]=w
     for a,c in ([(i,j),(j,i)]if i!=j else [(i,j)]):
      left[k,a].append((w,c,e));right[k+c,a+e].append((w,c,e))
  for keys,ar,kind in [([(k,d)for tt,k,d in f if tt==t],left,0),([(k,d)for tt,k,d in f if tt==t+1],right,1)]:
   s=t+kind
   for k,i in keys:
    v=f[s,k,i]
    x=ar[k,i]
    add(eq,[(w,1)for w,c,e in x]+[(v,-1)])
    if kind:
     add(eq,[(w,c)for w,c,e in x]+[(v,-3*k/s)])
     add(eq,[(w,e)for w,c,e in x]+[(v,-2*i/s)])
     # at each deletion endpoint q=c, h=e, the sum is the degree in T & {x}
     if k==0 and i>0:
      low=min(l for l in range(s+1) if min(cap*comb(l,2),3*l//2)>=i)
      add(le,[(w,s) for w,c,e in x if not e]+[(v,low-s)])
     if k>0:
      low=max(k-3,0)
      if cap==1 and k>=2:add(le,[(w,s)for w,c,e in x if c==k]+[(v,-(1 if k>3 else 2))])
      add(le,[(w,s*comb(c,2))for w,c,e in x]+[(v,-2*comb(k,2))])
    else:
     add(eq,[(w,c)for w,c,e in x]+[(v,-(3*comb(t,2)-3*k-i)/(n-t-1))])
     add(eq,[(w,e)for w,c,e in x]+[(v,-(3*t-2*i)/(n-t-1))])
  from collections import Counter
  shape=defaultdict(set)
  p=t+2
  for row in open("prof6.dat"):
   a,g,*v=map(int,row.split())
   if not a or a>p:continue
   digits=Counter([z//100 for z in v]+[z//10%10 for z in v])
   if digits[0]:continue
   assert all(u%(a-1)==0 for u in digits.values())
   ints=[z for z,c in digits.items()for _ in range(c//(a-1))]
   vshape=v+[x*10 for x in ints for _ in range(p-a)]+[0]*comb(p-a,2)
   shape[g].add(tuple(sorted(vshape)))
  for b in range(1,min(maxk(p),6)+1):
   counts={z:[(i,-comb(p,2)*(1+(z//100!=z//10%10)))] for (bb,z),i in hist.items()if bb==b}
   for sh in shape[b]:
    w=nxt()
    for code,m in Counter(sh).items():
     if code not in counts:raise ValueError((p,b,code,sh))
     counts[code].append((w,m))
   for v in counts.values():add(eq,v)
  print('t',t,'D',D,'rows',len(eq),len(le),flush=True)

 def build(rows):
  data=[];ia=[0];ja=[];rhs=[]
  for a,b in rows:
   ja.extend(a.keys());data.extend(a.values());ia.append(len(ja));rhs.append(b)
  return csr_matrix((data,ja,ia),shape=(len(rows),D)),np.array(rhs)
 A,b=build(eq);B,l=build(le)
 obj=np.zeros(D);obj[y[u,0]]=-1
 z=linprog(obj,A_ub=B,b_ub=l,A_eq=A,b_eq=b,method='highs-ipm',options={'threads':1})
 print(n,T,u,cap,z.status,z.fun,D,flush=True)
 if not z.success:return
 if verbose:
  for t in range(2,u+1):print(t,np.round([z.x[y[t,j]]for j in range(min(maxk(t),7)+1)],5))
 sel=[(i,j,z.x[v])for (t,i,j),v in f.items() if t==8 and i<2 and z.x[v]>1e-6]
 print('degrees',[(i,j,round(float(v),5))for i,j,v in sel])
 return z
if __name__=='__main__':upper()
