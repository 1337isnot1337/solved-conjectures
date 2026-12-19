from itertools import combinations
V=range(11)
T=[set() for _ in V]
for i in range(3):
 T[i]={(i+1)%3,3,4,5,6}
for base in (3,7):
 for i in range(4):
  T[base+i].add(base+(i+1)%4)
  if i<2:T[base+i].add(base+i+2)
for i in range(7,11):
 T[i].update({0,1,2})
 for j in range(3,7):
  T[i if i==j+6 else j].add(j if i==j+6 else i)
assert all(len(x)==5 for x in T) and all((i in T[j])!=(j in T[i]) for i,j in combinations(V,2))
def bad(x):return [v for v in V if sum(x[u]==x[v] for u in T[v])>2]
x=[0,0,1,0,0,1,1,2,2,2,2]
y=x.copy()
for _ in range(6):
 v,=bad(x)
 a,b,c=map(x.count,(0,1,2))
 assert sorted([a,b,c])==[3,4,4] and x.count(x[v])==4
 print(*x[:3],v)
 x[v]=1-x[v]
assert x==y and not bad([0,1,2,0,0,1,1,0,1,2,2])
