from itertools import product,permutations
from collections import Counter
dy={4,8,16}
CT=((5,), (3,7), (3,7), (3,7))
def cost(a,b):
    if a==b:return 0
    if 2 in (a,b):return 2
    return 4
def closes(paths):
    ns={i:[] for i in range(4)}
    ln=0
    for ends,length,d in paths:
        a,b=tuple(ends);ns[a].append((b,d[a]));ns[b].append((a,d[b]));ln+=length
    ns={i:e for i,e in ns.items() if e}
    if not all(len(es)==2 for es in ns.values()):return False
    start=next(iter(ns));seen={start};queue=[start]
    for i in queue:
        for j,_ in ns[i]:
            if j not in seen:seen.add(j);queue.append(j)
    if len(seen)!=len(ns):return False
    return ln+sum(cost(e[0][1],e[1][1]) for e in ns.values()) in dy


def run(y,cube,ds):
    D=[(-1,-1)]*4; D[y]=ds
    h=int(2 in ds)
    cp=[(frozenset((i,(i+1)%4)),fin,{i:cube if i==y else -1,(i+1)%4:cube if (i+1)%4==y else -1})
        for i in range(4) for fin in CT[i]]
    for i in (0,1):
        cp.extend((frozenset((i,i+2)),k,{i:cube if i==y else -1,i+2:cube if i+2==y else -1}) for k in (4,6))
    for inter in (0,1):
        cap=14+4*inter+2*h
        for L in product(range(4,cap-10,2),repeat=4):
            if sum(L)>cap or (sum(L)-cap)%4:continue
            pside=[(frozenset((i,(i+1)%4)),L[i]-1,{i:D[i][1],(i+1)%4:D[(i+1)%4][0]}) for i in range(4)]
            if any(closes((a,b)) for a,b in product(pside,cp)):continue
            goodq=[(0,1) if i!=y and inter and L[(i-1)%4]>=6 and L[i]>=6 else (0,) for i in range(4)]
            for q in product(*goodq):
                common=list(pside)
                for i in range(4):
                    if i==y:continue
                    a,b=(i-1)%4,(i+1)%4
                    common.append((frozenset((a,b)),L[a]+L[i]-4-4*q[i],{a:D[a][1],b:D[b][0]}))
                if any(closes((a,b)) for a,b in product(common,cp)):continue
                a,b=(y-1)%4,(y+1)%4
                for K in range(6,7+cap-sum(L),4):
                    for far in range(1+int(inter and (L[a]>4 or L[y]>4))):
                        ret=L[a]+L[y]+K-6-2*h-4*far
                        if ret<=0:continue
                        g=(frozenset((a,b)),ret,{a:-1,b:-1})
                        if any(closes((g,z)) for z in cp):continue
                        yield L,q,K,far,common+[g],cp
stats=Counter()
for y in range(4):
    for c,l0,l1,r0,r1 in sorted(set(permutations((0,0,1,1,2)))):
        for P,Q in product(run(y,c,(l0,l1)),run(y,c,(r0,r1))):
            stats['cube candidates']+=1
            L,q,K,far,p,cp=P
            M,s,J,fr,z,_=Q
            if any(closes((a,b)) for a,b in product(p,z)):continue
            if any(closes((a,b,f)) for a,b,f in product(p,z,cp)):continue
            def direct(i):
                return (frozenset((i,(i+1)%4)),CT[i][0],{j:c if j==y else -1 for j in (i,(i+1)%4)})
            if any(closes((a,b,direct(i),direct(i+2))) for a,b,i in product(p,z,(0,1))):continue
            stats['survivors']+=1
            print(y,(c,l0,l1,r0,r1),(L,q,K,far),(M,s,J,fr))
print(stats)
assert stats['cube candidates']==8 and stats['survivors']==0
