from frame import *
from check_blocker_catalog import decode_pivot
from collections import defaultdict
stats=defaultdict(list)
pairs=[(1<<i)|(1<<j) for i,j in combinations(range(9),2)]
for line in open('covers'):
 k,g,p=map(int,line.split())
 fa=decode_pivot(g,p)
 d=sorted(sum(x>>i&1 for x in fa)for i in range(9))
 m=sum(comb(sum(x&u==u for x in fa),2)for u in pairs)
 a0=sum(not (x&y) for x,y in combinations(fa,2))
 a2=30*(k-28)-2*a0
 stats[k].append((sum(y*y for y in d)-k*k,m,a2,d))
for k,v in sorted(stats.items()):
 print(k,len(v),'min',min(v),'min2',min(y[2]for y in v if y[2])if any(y[2]for y in v)else -1,'max2',max(y[2]for y in v),'parities',sum(y[2]==0 for y in v))

