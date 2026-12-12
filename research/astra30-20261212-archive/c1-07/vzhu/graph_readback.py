from collections import Counter
from itertools import combinations
p=open('zhu.col')
assert next(p)=='p edge 4325 37959\n'
a=[set() for _ in range(4326)]
for line in p:
 e,x,y=line.split()
 x,y=int(x),int(y)
 assert e=='e' and x!=y and min(x,y)>0 and x not in a[y]
 a[x].add(y);a[y].add(x)
seen={1}
while True:
 nxt=seen.union(*(a[i] for i in seen))
 if seen==nxt:break
 seen=nxt
assert len(seen)==4325
d=Counter(map(len,a[1:]))
print('Connected. Degrees',sorted(d.items()))
assert d=={5:10,9:864,10:576,11:1728,15:864,24:144,44:72,84:36,385:9,472:9,964:9,967:3,1426:1}
def split(t):
 return {i for i in seen if len(a[i])==t}
W=a[1]-split(5)
assert len(W)==1416
assert all(not (a[x]&W) for x in W)
for x in split(15):
 assert len(set(a[x])&W)==8
 # Exactly two other vertices with identical neighborhoods.
Xsets=Counter(frozenset(a[x]) for x in split(15))
assert len(Xsets)==288 and set(Xsets.values())=={3}
copies=[]
for g in split(967):
 comp=(a[g]-{1})|{g}
 comp=comp.union(*(a[v]-{1} for v in comp))
 assert len(comp)==1438 and not any(comp&c for c in copies)
 assert comp&W=={w for w in W if a[w]-{1}<=a[g]}
 assert all(a[v]<=(comp|{1}) for v in comp)
 copies.append(comp)
 for x in comp&split(472):assert a[x]==comp&W
print('Copy sizes',list(map(len,copies)),'distinct X parts',len(Xsets))
