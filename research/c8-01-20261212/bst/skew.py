from canon import *
def diagrams(n,b=0,m=0,s=0,lm=(),mm=(),disc=False):
 if n==0:
  yield lm,mm
  return
 for k in range(1,n+1):
  for a in (range(max(b,s-k+1),s+int(disc)) if s else [0]):
   yield from diagrams(n-k,a,k,a+k,(a+k,)+lm,(a,)+mm,disc)
def diagrams2(n,disc=False):
 # a new row [a,a+k) above previous [b,s) must end >=s and start b<=a<=s-1
 for k in range(1,n+1):
  yield from diagrams(n-k,0,k,k,(k,),(0,),disc)
@cache
def counts(l,m,limit):
 if l==m:return {():1}
 A=[v-i for i,v in enumerate(m)]
 B=[v-i for i,v in enumerate(l)]
 h=Counter()
 for i,a in enumerate(A):
  for k in range(1,min(limit,B[0]-a)+1):
   if a+k in A:continue
   L=sorted(A[:i]+[a+k]+A[i+1:],reverse=True)
   if any(j>b for j,b in zip(L,B)):continue
   mt=tuple(j+r for r,j in enumerate(L))
   for q,v in counts(l,mt,k).items():
    h[(k,)+q]+=v
 return h
if __name__=='__main__':
 import numpy as np,sys
 for n in range(2,int(sys.argv[1])+1):
  ct=0;bad=0;fa={}
  p=parts(n);M=np.array([[chi(v,m) for m in p] for v in p],dtype='int64')
  for l,m in diagrams2(n,len(sys.argv)>2):
   if l[0]<len(l):continue
   ct+=1
   c=counts(l,m,n);f=tuple(c[t] for t in p)
   if f not in fa:
    r=M@f
    if (r<0).any():
     if bad<2:print('bad',l,m,p[r.argmin()],min(r),f)
     bad+=1
    fa[f]=1
   if ct%200==0:counts.cache_clear()
  print(n,ct,len(fa),bad,flush=True)
