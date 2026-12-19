from collections import defaultdict
from paired import det, trans
import math
def inc(p,r):
    for i in range(r-1,0,-1):
        step=1<<(7*i-7)
        q=defaultdict(int)
        for a,v in p.items():
            ex=(a>>(7*i))%128
            for h in range(ex+1):
                q[a-127*step*h]+=math.comb(ex,h)*v
        p={k:v for k,v in q.items() if v}
    return p
for r in range(4,7):
    S=8-r
    A=trans(0,r,r+S)
    for s in range(S+1):
        p=det(A,r,s)
        q=inc(p,r)
        key=min(q,key=q.get)
        print(r,s,len(p),min(p.values()),len(q),q[key],[(key>>(7*i))%128 for i in range(r)],flush=True)
        if q[key]<0: break
