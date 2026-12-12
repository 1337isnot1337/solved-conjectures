from itertools import combinations
row=open('g75').read().strip()
G=[set() for v in range(22)]
for b,(v,u) in enumerate(((v,u) for v in range(22) for u in range(v))):
 if (ord(row[1+b//6])-63)>>(5-b%6)&1:
  G[v].add(u);G[u].add(v)
P=[{0,5,17},{7,9,16,20,21},{13,18}]
A=[{1,3,6,8,12,15},{2,4,10,11,14,19}]
V=set(range(22))
assert V==set.union(*(P+A)) and sum(map(len,P+A))==22
assert all(not G[x]&C for C in P+A for x in C)
assert set.intersection(*(set.union(*(G[x] for x in C)) for C in P))=={12,19}
def count(D):
 if not D: return 1
 v=min(D,key=lambda z: (len(D[z]),-len(G[z])))
 return sum(count({w:(L-{a} if w in G[v] else L) for w,L in D.items() if w!=v}) for a in D[v])
print('four',count({x:set(range(4)) for x in V}))
for v in sorted(G[12]&G[19]):
 print(v,count({x:({2} if x==12 else {3} if x==19 else {0,1} if x in G[v] else set(range(4))) for x in V-{v}}))
