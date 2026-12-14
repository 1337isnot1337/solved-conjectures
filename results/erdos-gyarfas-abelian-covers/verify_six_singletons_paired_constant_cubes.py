from itertools import combinations
from collections import Counter
def adjof(edges):
    adj={}
    for a,b in edges:
        if b in adj.get(a,()):return None
        adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
    return adj
def witness(adj):
    def go(v,p):
        for w in sorted(adj[v]):
            if w==p[0] and len(p) in (4,8,16):return p
            if w>p[0] and w not in p and len(p)<16:
                q=go(w,p+[w])
                if q:return q
    for a in sorted(adj):
        p=go(a,[a])
        if p:return p
    return None


from itertools import permutations
def shore(p):
 e=[(p+"t",p+"x"+str(i)) for i in range(3)]
 for i in range(3):
  a,b,c=p+f"p{i}",p+f"q{i}",p+f"r{i}"
  e.extend([(p+"x"+str(i),a),(a,c),(c,b),(b,p+"x"+str((i+1)%3))])
 return e,[p+z+str(i) for i in range(3) for z in ('p','q')]
A,L=shore("L");B,R=shore("R")
assert not witness(adjof(A)) and not witness(adjof(B))
counts=Counter();survivors=[]
for P in permutations(R):
 w=witness(adjof(A+B+list(zip(L,P))))
 if w:counts[len(w)]+=1
 else:survivors.append(P)
assert counts=={16:720} and not survivors, (counts,survivors)
print(counts)

def path_lengths(G,x,y):
 def visit(a,seen):
  if a==y:yield len(seen)-1;return
  for b in G[a]-seen:yield from visit(b,seen|{b})
 return frozenset(visit(x,{x}))
left=[path_lengths(adjof(A),a,b) for a,b in combinations(L,2)]
right=[path_lengths(adjof(B),a,b) for a,b in combinations(R,2)]
classes={frozenset(z) for z in ((2,4,8,10),(4,6,8,12),(4,6,10),(2,6,8,10))}
assert set(left)==set(right)==classes
assert all(any(14-p in q for p in P) for P in left for q in right)
print("two-edge direct cut",len(left)*len(right))
