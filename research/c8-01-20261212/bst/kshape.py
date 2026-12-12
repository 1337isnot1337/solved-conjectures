from hard import *
def compute(K):
 p=Path(f'weights{K}.pkl')
 if p.exists():return pickle.loads(p.read_bytes())
 # vector for all initial paths extended by ones
 vals={():{():1}};C={}
 for n in range(1,K+1):
  C={}
  for l in parts(n):
   sol=Counter()
   B={h-i for i,h in enumerate(l)}
   for x in B:
    for y in range(-len(l)+1,x):
     if y in B:continue
     k=x-y
     m=tuple(z for i,h in enumerate(sorted(B-{x}|{y},reverse=True))if(z:=h+i))
     for u,v in vals[m].items():
      if k==1:sol[u]+=v
      elif sum(u)==n-k and (not u or u[-1]>=k):sol[u+(k,)]+=v
   C[l]=sol
  vals.update(C)
  if n>1:
   for l in parts(n-1):vals[l]={u:v for u,v in vals[l].items() if sum(u)==n-1}
 p.write_bytes(pickle.dumps(C))
 return C
def run(n):
 X=compute(n)
 for u,x in [(1,1),(.999,1),(.99,1),(.95,.96),(.9,.91),(.666,.68)]:
  T={};M=0;J=0
  for l,C in X.items():
   if l[0]<len(l):continue
   t=p=0
   for q,v in C.items():
    if (sum(q)-len(q))%2==0:
     a=v*prod(u**k-((1-u)**k if k%2==0 else 0) for k in q)
     if sum(q)+2<=n:t+=a
     p+=a
    else:
     a=-v*prod(x**k+(1-x)**k for k in q)
     t+=a;p+=a
   T[l]=t/C[()],p/C[()]
  L=min(T,key=T.get)
  print(n,u,L,T[L],round(min(z[1] for z in T.values()),4),sum(z[0]<0 for z in T.values()),round(min(z[0] for l,z in T.items() if l[0]<=n*.7),5),flush=True)
if __name__=='__main__':
 import sys
 for k in sys.argv[1:]:run(int(k))
