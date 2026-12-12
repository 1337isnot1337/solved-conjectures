from itertools import permutations,combinations,product
from collections import Counter,defaultdict
perm=list(permutations(range(3)))
def mul(i,j):return perm.index(tuple(perm[i][a] for a in perm[j]))
inv=[next(j for j in range(6) if mul(i,j)==0) for i in range(6)]
def order(a):return 1 if not a else 2 if inv[a]==a else 3
def pair(i,j,e):
 return {tuple(sorted((3*i+a,3*i+b,3*j+t))) for t in range(3) for a,b in combinations(range(3),2) if perm[e][t] not in (a,b)}
def trip(i,j,k,D):
 def ok(a,b,c):
  return perm[D[i,j]][b]!=perm[D[i,k]][c] and perm[D[j,i]][a]!=perm[D[j,k]][c] and perm[D[k,i]][a]!=perm[D[k,j]][b]
 avail=[(a,b,c) for a,b,c in product(range(3),repeat=3) if ok(a,b,c)]
 for l in combinations(avail,6):
  if all(len({(t[u],t[v]) for t in l})==6 for u,v in [(0,1),(0,2),(1,2)]):
   return {(3*i+a,3*j+b,3*k+c) for a,b,c in l}
def graph(n,D):
 E={(3*i,3*i+1,3*i+2) for i in range(n)}
 for i,j in permutations(range(n),2): E.update(pair(i,j,D[i,j]))
 for i,j,k in combinations(range(n),3):
  s=trip(i,j,k,D)
  if not s:return None
  E.update(s)
 return E
def test(n,E,strong=0):
 if not E:return 'no'
 V=list(range(3*n))
 N=defaultdict(set)
 for e in E:
  for i,(u,v) in enumerate([(e[1],e[2]),(e[0],e[2]),(e[0],e[1])]):N[u,v].add(e[i])
 def nb(x,y):return N[min(x,y),max(x,y)]
 for a,b,c in E:
  A,B,C=nb(b,c),nb(a,c),nb(a,b)
  if len(A|B|C)!=len(A)+len(B)+len(C):return '4'
  if any(N[x,y]&N[x,z]&N[y,z] for x,y,z in []):return '?'
  for l in (A,B,C):
   if any(nb(u,v)&l for u,v in combinations(l,2)):return 'book'
  if strong:
   e={a,b,c}
   for l,m in [(A,B),(B,C),(C,A)]:
    if any(len(nb(x,y)&e)>1 for x in l for y in m):return 'W'
 if any(sum(t in E for t in combinations(e,3))>=5 for e in combinations(V,5)):return '5'
 return 'ok'
def record(d):
 a,b,c,e=d
 return {(0,1):0,(0,2):0,(1,0):a,(2,0):b,(1,2):c,(2,1):e}
def typ(D):
 return tuple(order(mul(D[i,j],D[j,i])) for i,j in combinations(range(3),2))
if __name__=='__main__':
 print(perm)
 for a in range(6):
  E=graph(2,{(0,1):0,(1,0):a})
  print(a,test(2,E,True))
 C=Counter()
 rows=defaultdict(list)
 for d in product(range(6),repeat=4):
  D=record(d); E=graph(3,D)
  s=test(3,E,True)
  C[s]+=1
  if s=='ok':rows[tuple(sorted(typ(D)))].append(d)
 print(C)
 for t,d in sorted(rows.items()):print(t,len(d),d[:4])
 import json
 json.dump([list(d) for l in rows.values() for d in l],open("rowsok","w"))
