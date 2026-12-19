from itertools import product
from collections import Counter
dy={4,8,16}
CT=((5,), (3,7), (3,7), (3,7))
def add(p,q):
    return 2*sum(x^y for x,y in zip(p,q))
def result(T,x,D):
    # D[i] is (entry from previous side, departure along next side)
    Sd=[(D[i][1],D[(i+1)%4][0]) for i in range(4)]
    j=2-(x>=0)
    ownhigh=x>=0 and T=='N'
    hi=ownhigh and D[x][0]!=D[x][1]
    vals=(None,) if T=='C' else range(j+1)
    for inter in vals:
        cap=14+4*j if T=='C' else 10+4*j+4*inter+2*hi
        for L in product(range(4,cap-10,2),repeat=4):
            if sum(L)>cap or (sum(L)-cap)%4:continue
            if any(L[i]-1+2*sum(Sd[i])+k in dy for i in range(4) for k in CT[i]):continue
            opts=[(0,1) if i!=x and L[(i-1)%4]>=6 and L[i]>=6 and inter!=0 else (0,) for i in range(4)]
            for q in product(*opts):
                if T=='C' and sum(q)>j:continue
                paths=[(frozenset((i,(i+1)%4)),L[i]-1,{i:D[i][1],(i+1)%4:D[(i+1)%4][0]}) for i in range(4)]
                for i in range(4):
                    if ownhigh and i==x:continue
                    a,b=(i-1)%4,(i+1)%4
                    length=L[a]+L[i]-4-4*q[i]
                    arr={a:D[a][1],b:D[b][0]}
                    if any(length+2*sum(arr.values())+k in dy for k in (4,6)):break
                    paths.append((frozenset((a,b)),length,arr))
                else:
                    if not ownhigh:
                        yield L,q,paths
                        continue
                    i=x; a,b=(i-1)%4,(i+1)%4
                    arr={a:D[a][1],b:D[b][0]}
                    for K in range(6,7+cap-sum(L),4):
                        for far in range(1+int(inter>0 and (L[a]>4 or L[i]>4))):
                            length=L[a]+L[i]+K-6-2*hi-4*far
                            if length<=0 or any(length+2*sum(arr.values())+k in dy for k in (4,6)):continue
                            yield L,q,paths+[(frozenset((a,b)),length,arr)]
def options(T,x):
    if x<0:return [((0,0),(0,0))]
    if T=='C':return [((0,0),(1,1)),((1,1),(1,1))]
    return [((0,1),(1,1)),((1,0),(1,1)),((1,1),(0,0))]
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
    return ln+2*sum(e[0][1]^e[1][1] for e in ns.values()) in dy

def sample():
    for types in (('C','C'),('C','N'),('N','N')):
        cnt=Counter(); examples=[]
        for x,y in product((-1,0,1,2,3),repeat=2):
            if x==y:continue
            for (a,b),(c,d) in product(options(types[0],x),options(types[1],y)):
                D0=tuple(a if i==x else d if i==y else (0,0) for i in range(4))
                D1=tuple(c if i==y else b if i==x else (0,0) for i in range(4))
                for (L,q,P),(M,r,Q) in product(result(types[0],x,D0),result(types[1],y,D1)):
                    cnt['cube candidates']+=1
                    if any(f==g and u+v+2*sum(p[i]^z[i] for i in f) in dy
                           for f,u,p in P for g,v,z in Q):continue
                    cube=[]
                    for i in range(4):
                        a,b=i,(i+1)%4
                        cube.extend((frozenset((a,b)),k,{a:0,b:0}) for k in CT[i])
                    for i in (0,1):
                        a,b=i,i+2
                        cube.extend((frozenset((a,b)),k,{a:0,b:0}) for k in (4,6))
                    if any(closes((f,g,c)) for f,g,c in product(P,Q,cube)):continue
                    cube_side=lambda i: (frozenset((i,(i+1)%4)), CT[i][0],{i:0,(i+1)%4:0})
                    if any(closes((f,g,cube_side(i),cube_side(i+2))) for f,g,i in product(P,Q,(0,1))):continue
                    cnt['survivors']+=1
                    cnt[(x,y,a,c)]+=1
                    if len(examples)<12:examples.append((x,y,a,c,L,q,M,r))
        print(types, dict(cnt))
        assert cnt['cube candidates']=={('C','C'):4,('C','N'):12,('N','N'):52}[types]
        assert cnt['survivors']==0
if __name__=='__main__': sample()
