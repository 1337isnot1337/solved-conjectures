from itertools import combinations, permutations
from random import Random

def switch_checks(n):
    edges=list(combinations(range(n),2))
    masks=[sum(1<<i for i,(a,b) in enumerate(edges) if ((z>>a)^(z>>b))&1) for z in range(1<<(n-1))]
    transitive={sum(1<<i for i,(a,b) in enumerate(edges) if order[a]<order[b]) for order in permutations(range(n))}
    pushable={t^mask for t in transitive for mask in masks}
    forbidden=[]
    for quartet in combinations(range(n),4):
        local=[i for i,(a,b) in enumerate(edges) if a in quartet and b in quartet]
        supports=sum(1<<i for i in local)
        patterns=set()
        for d in range(64):
            out=dict.fromkeys(quartet,0)
            word=0
            for j,i in enumerate(local):
                a,b=edges[i]
                out[(a,b)[(d>>j)&1]]+=1
                word|=((d>>j)&1)<<i
            if sorted(out.values()) in ([0,2,2,2],[1,1,1,3]):
                patterns.add(word)
        assert len(patterns)==16
        forbidden.append((supports,patterns))
    for x in range(1<<len(edges)):
        assert (x in pushable)==all((x&m) not in bad for m,bad in forbidden)
    return 1<<len(edges)

def rank(vectors):
    basis={}
    for x in vectors:
        while x:
            i=x.bit_length()-1
            if i in basis:
                x^=basis[i]
            else:
                basis[i]=x
                break
    return len(basis)

def tests(rng, rounds):
    edges=list(combinations(range(4),2))
    quads=[[i for i,(x,y) in enumerate(edges) if (x,y) not in match] for match in (
        {(0,1),(2,3)}, {(0,2),(1,3)})]
    for trial in range(rounds):
        rows=[]
        for step in range(4):
            bits=rng.sample(range(11),6)
            new=[sum(1<<bits[i] for i in quad) for quad in quads]
            h=rank(rows)+2-rank(rows+new)
            maps={}
            for word in range(1<<11):
                old=tuple((word&r).bit_count()%2 for r in rows)
                val=tuple((word&r).bit_count()%2 for r in new)
                maps.setdefault(old,set()).add(val)
            assert all(len(s)==1<<(2-h) for s in maps.values())
            rows+=new
    return 4*rounds

def affine(rng, rounds):
    for _ in range(rounds):
        n=rng.randrange(4,9)
        edges=[e for e in combinations(range(n),2) if rng.random()<.57]
        if not edges: continue
        r=rng.randint(1,min(4,len(edges)))
        while True:
            columns=[rng.randrange(1<<r) for e in edges]
            if rank(columns)==r: break
        piv=[]
        for i,col in enumerate(columns):
            if rank([columns[j] for j in piv]+[col])>len(piv):
                piv.append(i)
        parts=[{v} for v in range(n)]
        for i in piv:
            u,v=edges[i]
            a=next(p for p in parts if u in p)
            b=next(p for p in parts if v in p)
            if a is not b: a.update(b);parts.remove(b)
        which={v:j for j,p in enumerate(parts) for v in p}
        assert max(map(len,parts))<=r+1
        syndrome=0
        for i,(u,v) in enumerate(edges):
            if i not in piv and (which[u]>which[v] or (which[u]==which[v] and rng.getrandbits(1))):
                syndrome^=columns[i]
        outcomes={syndrome}
        for i in piv: outcomes|={v^columns[i] for v in outcomes}
        assert len(outcomes)==1<<r
    return rounds

rng=Random(76113)
print("tournaments",sum(switch_checks(n) for n in range(3,7)))
print("syndrome insertions",tests(rng,70))
print("pivot systems",affine(rng,1000))
