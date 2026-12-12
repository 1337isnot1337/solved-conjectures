import math,itertools
def primes(limit):
 for p in range(2,limit+1):
  if all(p%k for k in range(2,1+math.isqrt(p))):yield p
def tables(q,p):
 n=1
 while p**n<q:n+=1
 if n==1:
  for g in range(2,p+1):
   E=[pow(g,i,p) for i in range(p-1)]
   if len(set(E))==p-1:break
  return E,lambda x,y:(x-y)%p
 def add(x,y):
  if p==2:return x^y
  t=0;e=1
  while x or y:t+=((x%p+y%p)%p)*e;x//=p;y//=p;e*=p
  return t
 def scalar(x,k):
  if p==2:return x*k
  t=0;e=1
  while x:t+=x*k%p*e;x//=p;e*=p
  return t
 for m in range(1,q):
  if not m%p:continue
  E=[];x=1
  while True:
   E.append(x)
   x=add((x*p)%q,scalar(m,x*p//q))
   if x==1:break
  if len(E)==q-1:return E,lambda x,y:add(x,scalar(y,p-1))
def data(q,p):
 E,sub=tables(q,p);N=q-1;L={v:i for i,v in enumerate(E)};L[0]=-1
 tab=[(L[sub(x,sub(0,1))],L[x]) for x in range(q)]
 ds={}
 for d in range(1,q-1):
  if math.gcd(d,N)!=1:continue
  if (d*p)%N in ds:pass
  S=frozenset(L[sub(E[i*d%N] if i>=0 else 0,E[j*d%N] if j>=0 else 0)] for i,j in tab)
  assert -1 not in S
  ds[d]=S
 return ds
def run(q,p):
 ds=data(q,p);N=q-1
 # Any two exponents can coexist only if sets of slopes are disjoint after rotation modulo gcd.
 ds={d:S for d,S in ds.items() if d==1 or 13*len(S)<=N or any(math.gcd(d-e,N)>0 and len(set(t%math.gcd(d-e,N) for t in S))<math.gcd(d-e,N) for e in ds if len(ds[e])<len(S))}
 def comp(d,a,e,b):
  g=math.gcd(d-e,N)
  return not { (t+a)%g for t in ds[d]}.intersection((t+b)%g for t in ds[e])
 ans=[]
 for d,S in ds.items():
  if len(S)>1 and len(S)*13==N: ans.append(('single',q,d,sorted(S)[:18]))
  if len(S)**2>N*5:continue
  if len(S)>1 and len(S)<=N-12 and any(comp(d,a,1,0) for a in range(N)):ans.append(('mix',q,d,len(S),math.gcd(d-1,N)))
 if ans:print(ans[:10],flush=True)
if __name__=='__main__':
 import sys
 limit=int(sys.argv[1])
 Q=[]
 for p in primes(limit):
  q=p
  while q<=limit:
   if q>14 and (q!=p or (q-1)%13==0):Q.append((q,p))
   q*=p
 for q,p in sorted(Q):run(q,p)
