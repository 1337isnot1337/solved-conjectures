from itertools import combinations, product, permutations
from collections import Counter
# underlying label C=2,3,4, a,b=0,1
C=(2,3,4)
lab=[p for p in combinations(range(5),2) for _ in range(1+(p[0]<2<=p[1]))]
pairs=list(combinations(C,2))
def groups(p):return tuple(i for i,t in enumerate(lab) if t==p)
def mask(it):return sum(1<<i for i in it)
stars=[mask(i for i,t in enumerate(lab) if v in t) for v in range(5)]
def paths(i,j):
 for u,v,w in permutations(set(range(5))-{i,j}):
  pts=(i,u,v,w,j)
  for ps in product(*(groups(tuple(sorted((x,y)))) for x,y in zip(pts,pts[1:]))):
   yield mask(ps)
def supports():
 for s in product(*(paths(i,j) for i,j in pairs)):
  good=True
  for a,b in combinations(range(3),2):
   overlap=s[a]&s[b]
   i,=set(pairs[a])&set(pairs[b])
   if overlap.bit_count()>1 or overlap&stars[i]:
    good=False;break
  if good:yield s
def all_perms():
 for c,ab in product(permutations(C),permutations((0,1))):
  perm=ab+c
  p0=[min(groups(tuple(sorted((perm[i],perm[j]))))) for i,j in lab]
  for bits in range(64):
   t=[0]+[((bits>>i)&1)^e for i in range(6) for e in (0,1)]+[0]*3
   yield tuple((pairs.index(tuple(sorted((perm[i],perm[j]))))) for i,j in pairs),[p0[i]+t[i] for i in range(16)]
def reps():
 S=set(supports()); reps=[]
 while S:
  a=min(S);reps.append(a)
  for p,t in all_perms():
   s=[0]*3
   for j,k in enumerate(p):
    s[k]=mask(t[i] for i in range(16) if a[j]>>i&1)
   S.discard(tuple(s))
 return reps
if __name__=='__main__':
 print('S',len(list(supports())),len(reps()))
 print(Counter(sum(t&1 for t in s) for s in reps()))
 for s in reps()[:5]:print([[i for i in range(16) if t>>i&1] for t in s])
