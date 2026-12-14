from itertools import product,permutations
from collections import Counter
dy={4,8,16}
CT=((5,), (3,7), (3,7), (3,7))

core0=[('A','u'),('u','M'),('M','w'),('w','B')]
core1=core0+[('A','v'),('B','v'),('v','T')]
core2=core1+[('M','h'),('T','h'),('h','J')]
mods=[(core0,'AABBM','M'),(core1,'ABMTT','AB'),(core2,'ABJJT','T')]
def costs(core,ports):
    adj={a:set() for e in core for a in e}
    for a,b in core: adj[a].add(b);adj[b].add(a)
    ret={}
    for a,b in product(set(ports),repeat=2):
        def visit(v,visited):
            if v==b:return {len(visited)-1}
            return set().union(*(visit(t,visited|{t}) for t in adj[v]-visited))
        ret[a,b]=tuple(sorted(visit(a,{a})))
    ret['-','-']=(0,)
    return ret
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
    return any(ln+sum(t) in dy for t in product(*(turns[e[0][1],e[1][1]] for e in ns.values())))


def run(y,cube,ds):
    D=[('-','-')]*4; D[y]=ds
    h=int((ds[0] in minor) != (ds[1] in minor))
    cp=[(frozenset((i,(i+1)%4)),fin,{i:cube if i==y else '-',(i+1)%4:cube if (i+1)%4==y else '-'})
        for i in range(4) for fin in CT[i]]
    for i in (0,1):
        cp.extend((frozenset((i,i+2)),k,{i:cube if i==y else '-',i+2:cube if i+2==y else '-'}) for k in (4,6))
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
                        g=(frozenset((a,b)),ret,{a:'-',b:'-'})
                        if any(closes((g,z)) for z in cp):continue
                        yield L,q,K,far,common+[g],cp
for core,ports,minor in mods:
    turns=costs(core,ports)
    stats=Counter()
    for y in range(4):
        for c,l0,l1,r0,r1 in sorted(set(permutations(ports))):
            for P,Q in product(run(y,c,(l0,l1)),run(y,c,(r0,r1))):
                stats['cube candidates']+=1
                L,q,K,far,p,cp=P
                M,s,J,fr,z,_=Q
                if any(closes((a,b)) for a,b in product(p,z)):continue
                if any(closes((a,b,f)) for a,b,f in product(p,z,cp)):continue
                def direct(i):
                    return (frozenset((i,(i+1)%4)),CT[i][0],{j:c if j==y else '-' for j in (i,(i+1)%4)})
                if any(closes((a,b,direct(i),direct(i+2))) for a,b,i in product(p,z,(0,1))):continue
                stats['survivors']+=1
                print(y,(c,l0,l1,r0,r1),(L,q,K,far),(M,s,J,fr))
    assert stats['survivors']==0 and stats['cube candidates']==(8 if ports=='AABBM' else 0),stats
    print(ports,stats)

def path(a,b,length,y,site):
    return frozenset((a,b)),length,{j:(site if j==y else '-') for j in (a,b)}

def candidates_cubic(y,site,cube):
    cp=[path(i,(i+1)%4,ln,y,cube) for i in range(4) for ln in CT[i]]
    cp += [path(i,i+2,ln,y,cube) for i in (0,1) for ln in (4,6)]
    for special in range(4):
        L=[6 if i==special else 4 for i in range(4)]
        F=[path(i,(i+1)%4,L[i]-1,y,site) for i in range(4)]
        F += [path((i-1)%4,(i+1)%4,L[(i-1)%4]+L[i]-4,y,site) for i in range(4)]
        if any(closes((a,b)) for a,b in product(F,cp)): continue
        yield special,F,cp

d1=[(core0,'AABB','M','A'),(core0,'AABB','M','B'),(core1,'BMTT','AB','T'),(core1,'AMTT','AB','T'),(core2,'ABJJ','T','J')]
for core,ports,minor,seam in d1:
    turns=costs(core,ports)
    stats=Counter()
    for y in range(4):
        for c,p,l,r in set(permutations(ports)):
            if p!=seam:continue
            x=list(candidates_cubic(y,p,c))
            z=list(run(y,c,(l,r)))
            stats['cubic/cube']+=len(x)
            stats['noncubic/cube']+=len(z)
            for (sp,P,cp),(L,q,K,far,Q,_) in product(x,z):
                stats['both']+=1
                if any(closes((a,b)) for a,b in product(P,Q)):continue
                if any(closes((a,b,k)) for a,b,k in product(P,Q,cp)):continue
                def direct(i):
                    return path(i,(i+1)%4,CT[i][0],y,c)
                if any(closes((a,b,direct(i),direct(i+2))) for a,b,i in product(P,Q,(0,1))):continue
                stats['survives']+=1
                print(ports,y,c,p,l,r,sp,L,q,K,far)
    assert stats['cubic/cube']==0 and stats['survives']==0,stats
    print(ports,seam,stats)
