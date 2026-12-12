from jtable import *
T=defaultdict(list)
for i,j,l,w in cases():
 if i not in J or j not in J:continue
 r=int(3*term(i,j))-3*len(l)
 if r<2:T[i,j].append((r,l))
def check(U,L):
 E=triples(2)
 for i,h in enumerate(U,6):E.update((*z,i) for z in LT[h])
 for (i,j),(r,w) in zip(combinations(range(6,6+len(U)),2),L):
  E.update((x,i,j) for x in w)
 return good(6+len(U),E)
D=Counter();c=0
for U in combinations(J,3):
 for L in product(*(T[i,j] for i,j in combinations(U,2))):
  z=tuple(sorted(r for r,w in L))
  if z[0]==-2 and sum(z)<-2 or z==(-1,-1,-1):
   b=check(U,L)
   D[z,b]+=1
   if b and c<20:print(U,L);c+=1
print(D)
D=Counter()
for U in combinations(J,4):
 for L in product(*(T[i,j] for i,j in combinations(U,2))):
  if sum(r==-1 for r,w in L)<5: continue
  b=check(U,L)
  D[b]+=1
  if b:print(U,L)
print(D)
