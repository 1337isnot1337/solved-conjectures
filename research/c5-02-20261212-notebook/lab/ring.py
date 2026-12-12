import itertools as it
from functools import cache
from collections import Counter,defaultdict
n=11
@cache
def noncross(xs):
 if len(xs)==0:return [()]
 parts=[]
 for k in [2,3]:
  for jj in it.combinations(range(1,len(xs)),k-1):
   ii=(0,)+jj+(len(xs),)
   block=tuple(xs[i] for i in ii[:-1])
   for p in it.product(*(noncross(xs[a+1:b]) for a,b in zip(ii,ii[1:]))):
    parts.append((block,)+sum(p,()))
 return parts
def partitions(n):
 for k in range(4,n+1):
  for sub in it.combinations(range(n),k):
   yield from noncross(sub)
def test(E,B):
 adj=defaultdict(list)
 for x,y,s in E:
  adj[x].append((y,s)); adj[y].append((x,s))
 if any(len(adj[x])!=3 for x in B):return
 signs={}
 for x in B:
  for y,s in adj[x]:
   z=x
   while y not in B:
    if len(adj[y])!=2:return
    (a,t),(b,u)=adj[y]
    if a==z:z,y,s=y,b,s^u
    else:z,y,s=y,a,s^t
   if x<y:signs[x,y]=s^1
 if len(signs)!=6:return
 b={min(B):0}
 for j in B-{min(B)}:b[j]=signs[min(B),j]
 if all(b[x]^b[y]==v for (x,y),v in signs.items()):
  return tuple(sorted(b.items()))
def eqs(P):
 T=[p for p in P if len(p)==3]
 Q=[p for p in P if len(p)==2]
 centers=set(range(n,n+len(T)))
 m=sum(P,())
 # index in cycle = -2*index mod 11
 R=sorted(m,key=lambda x:-2*x%n)
 L=len(R);ranks=[-2*x%n for x in R]
 arcs=[(R[i-1],R[i],((ranks[i]-ranks[i-1])%n)%2) for i in range(L)]
 A=[(x,y,0) for x,y in Q]+[(n+j,x,0) for j,p in enumerate(T) for x in p]
 # omit disjoint arcs
 omit=(L+len(T)-4)//2
 for I in it.combinations(range(L),omit):
  if any((i+1)%L in I for i in I):continue
  B=(set(R)|centers)-{x for i in I for x in arcs[i][:2]}
  t=test(A+[arc for i,arc in enumerate(arcs) if i not in I],B)
  if t:yield t
@cache
def bad(t):
 mask=sum(1<<i for i,b in t if i<n);bits=sum(1<<i for i,b in t if i<n and b)
 return sum(1<<i for i in range(1<<n) if (i&mask) in (bits,mask^bits))
def calc():
 units=Counter();zero=Counter()
 allb=(1<<(1<<n))-1
 forb=0
 for P in partitions(n):
  e=set(eqs(P))
  if not e:continue
  k=sum(len(p)==3 for p in P)
  units[k]+=1
  if k:
   # use a single fixed forest, try subsets of arcs joining pairs of terminals, and drop individual components
   continue
  q=0
  for t in e:q|=bad(t)
  if q&1:zero[k]+=1
  forb|=q
 good=[format(i,'011b') for i in range(1<<n) if not ((forb>>i)&1)]
 ss=[''.join(s[5*j%11] for j in range(11)) for s in good]
 print(units,zero,len(good),Counter(sum(a==b for a,b in zip(s,s[1:]+s[:1])) for s in ss))
 print('star sequence reps', sorted(set(min(w[i:]+w[:i] for i in range(11) for w in [s,s[::-1],s.translate(str.maketrans('01','10')),s[::-1].translate(str.maketrans('01','10'))]) for s in ss))[:45])
if __name__=='__main__':calc()
