"""Replay circular receiver trimming and matching with actual vertices."""
from collections import defaultdict
from random import Random

def comps(sets):
    remaining=set(range(len(sets)));out=[]
    while remaining:
        i=remaining.pop(); todo=[i]; item=[i]
        while todo:
            z=todo.pop()
            Ns={j for j in remaining if sets[z]&sets[j]}
            remaining-=Ns;todo.extend(Ns);item.extend(Ns)
        out.append(item)
    return out

def match(lists,rng):
    owner={}
    candidates=[rng.sample(sorted(R),len(R)) for R in lists]
    def augment(i,seen):
        for s in candidates[i]:
            if s in seen:continue
            seen.add(s)
            if s not in owner or augment(owner[s],seen):
                owner[s]=i;return True
        return False
    for i in range(len(lists)):
        assert augment(i,set())
    return {i:s for s,i in owner.items()}

def lift(t,a,r,d,rng):
    # Receivers each have t dedicated ports and t consecutive extra ports
    # before their own block. Anchors have disjoint 2t-private supply per
    # vertex. Extra actual anchor edges may cross that separation freely.
    limits=[rng.randint(1,2 if d==1 else 5) for _ in range(a)]
    offset=t+sum(t for _ in range(r))
    n=offset+2*t*sum(limits)
    shift=rng.randrange(n)
    perm=lambda v:(v+shift)%n
    original=[{perm(t*i+j) for j in range(2*t)} for i in range(r)]
    trim=[{x for x in B if (x+1)%n in B} for B in original]
    B=[]
    for m in limits:
        W=[]
        for _ in range(m):
            A={perm(offset+j) for j in range(2*t)};offset+=2*t
            A.update(rng.sample(range(n),rng.randrange(6)))
            W.append(A)
        B.append(W)
    assert offset==n
    lists=[R for W in B for R in (W[0],W[-1])]+trim
    M=match(lists,rng)
    mandatory={}
    for i,m in enumerate(limits):
        u,v=M[2*i],M[2*i+1]
        path=[('a',i,k) for k in range(m)]
        mandatory[u]=(v,path);mandatory[v]=(u,path[::-1])
    receiver={M[2*a+i]:i for i in range(r)}
    tails=set(mandatory)
    chains={}
    for last in tails:
        z=last;L=[z]
        while (z-1)%n not in tails:
            z=(z-1)%n;L.append(z)
        chains[last]=L[::-1]
    pieces=[]
    for last in sorted(tails):
        other,path=mandatory[last]
        if last<other:pieces.append([*chains[last],*path,*chains[other][::-1]])
    base=sum(pieces,[])
    # Natural arcs survive in either orientation because chain pieces
    # may have been reversed when anchored pairs were combined.
    visits={}
    for tail,i in receiver.items():
        visits[frozenset((tail,(tail+1)%n))]=[('b',i,0),('b',i,1)]
    cyc=[]
    for x,y in zip(base,base[1:]+base[:1]):
        cyc.append(x)
        P=visits.pop(frozenset((x,y)),[])
        cyc+=P
    assert not visits
    assert len(cyc)==len(set(cyc))==n+sum(limits)+2*r
    def legal(x,y):
        if isinstance(x,int) and isinstance(y,int):return x!=y
        if isinstance(y,int):x,y=y,x
        if isinstance(x,int):
            return x in (B[y[1]][y[2]] if y[0]=='a' else original[y[1]])
        return x[:2]==y[:2] and abs(x[2]-y[2])==1
    assert all(legal(x,y) for x,y in zip(cyc,cyc[1:]+cyc[:1]))


def main():
    rng=Random(390)
    checks=0
    for n in range(4,13):
        for _ in range(220):
            F=[]
            for j in range(rng.randint(1,10)):
                a=rng.randrange(n);s=rng.randint(1,n)
                F.append({(a+i)%n for i in range(s)})
            for C in comps(F):
                U=set.union(*(F[i] for i in C))
                T={z for i in C for z in F[i] if (z+1)%n in F[i]}
                assert len(U-T)<=1
            checks+=1
    for j in range(400):
        d=rng.randint(1,2)
        t=rng.randint(max(3,2*d+1),8)
        lift(t,rng.randrange(1,10),rng.randrange(1,24),d,rng)
    print(f'{checks} full and partial circular-arc trimming families; 400 real mixed-interface Hamilton lifts')

if __name__=='__main__':
    main()
