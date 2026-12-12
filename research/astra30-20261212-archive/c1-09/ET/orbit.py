from extension import *
from math import factorial
def base(G):
 n=len(G)
 return tuple(G[i][j] for j in range(n) for i in range(j))
def graph(n,word):
 G=[[-1]*n for i in range(n)]
 for c,(i,j) in zip(word,((i,j) for j in range(n) for i in range(j))):
  G[i][j]=G[j][i]=c
 return G
def index(n,u):
 a,b=sorted(u)
 return b*(b-1)//2+a
def sym(n):
 k=n*(n-1)//2
 perms=np.array([p+(p[0]+3,p[1]+3,p[2]+3) for p in permutations(range(3))])
 return [(p,g,tuple(index(n,(p[i],p[j])) for j in range(n) for i in range(j))) for p in permutations(range(n)) for g in perms.tolist()]
def expand(graphs,n):
 S=sym(n)
 seen=set()
 out=[]
 for w in graphs:
  G=graph(n-1,w)
  for ext in rows(G):
   z=w+ext
   if z in seen: continue
   out.append(z)
   seen.update(tuple(a[z[i]] for i in e) for p,a,e in S)
 print(n,len(out),len(seen),flush=True)
 return out
def orbits(n):
 g=[()]
 for i in range(2,n+1):
  g=expand(g,i)
 return g
def twin(w,n):
 G=graph(n,w)
 return any(all(G[i][x]==G[j][x] for x in range(n) if x not in {i,j}) for i,j in combinations(range(n),2))
def bell(G):
 n=len(G)
 if n<4:return True
 for i,j in combinations(range(n),2):
  if all(G[i][x]==G[j][x] for x in range(n) if x not in {i,j}):
   if bell([[c for a,c in enumerate(row) if a!=i] for b,row in enumerate(G) if b!=i]):return True
 return False
if __name__=='__main__':
 g=orbits(4)
 print(sum(twin(w,4) for w in g),sum(bell(graph(4,w)) for w in g))
