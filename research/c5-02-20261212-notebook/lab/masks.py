from ring import *
def name(S):return ','.join(''.join('ABCDEFGHIJK'[x] for x in t) for t in S)
def neg(i):
 return tuple(j for j in range(n) if ((i>>((5*j)%n))^(i>>((5*(j+1))%n)))&1==0)
def case(q):
 print(name(q),[dict(t) for t in eqs(q)])
groups={}
for k in [4,6,8,10]:
 for sub in it.combinations(range(n),k):
  for p in noncross(sub):
   if max(map(len,p))>2: continue
   e=set(eqs(p))
   for t in e:groups.setdefault(t,p)
 print(k,len(groups))
mask=0
for t,p in groups.items(): mask|=bad(t)
print({min(tuple(sorted((x-i)%11 for x in neg(z))) for i in range(11)) for z in range(2048) if not (mask>>z&1)})
for t,p in groups.items():
 print(name(p),'->',' '.join('ABCDEFGHIJK'[i]+str(b) for i,b in t))
