from itertools import combinations
import sys,time
def subs(x):
 i=x
 while True:
  yield i
  if i==0:return
  i=(i-1)&x
def flags(n,k):
 for I in combinations(range(n),k):
  yield sum(1<<i for i in I)
def rank(n,t,show=False,limit=0):
 N=(1<<n)-1
 T=list(flags(n,t));id={x:1<<i for i,x in enumerate(T)}
 P={}
 def add(r):
  while r:
   piv=r.bit_length()-1
   if piv not in P:P[piv]=r;return
   r^=P[piv]
 for x in flags(n,t+1):
  add(sum(id[x^1<<i] for i in range(n) if x>>i&1))
 start=len(P)
 for k in sorted(flags(n,t-1)):
  R={}
  for l in subs(k):
   y=(k+l)%N
   if y.bit_count()!=t-1:continue
   for i in range(n):
    s=1<<i
    if y&s:continue
    val=id[y|s]
    for u in subs(l):
     for v in [s,-s,0,-2*s]:
      e=(2*u+v)%N
      if not e:continue
      j=min(e,N-e)
      R[j]=R.get(j,0)^val
  for e in R:add(R[e])
  if len(P)==len(T):break
  if limit and k>=limit:break
 free=[x for i,x in enumerate(T) if i not in P]
 if show and free:print('ex',n,t,[bin(x) for x in free[:8]],flush=True)
 return len(T)-len(P),k
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  for t in range(2,n):
   s=time.time();print(n,t,*rank(n,t,True),round(time.time()-s,3),flush=True)
