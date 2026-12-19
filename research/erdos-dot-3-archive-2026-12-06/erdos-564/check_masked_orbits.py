"""Finite replay of scalar-orbit laws with arbitrary fixed masks."""
from itertools import combinations
from collections import Counter
from random import Random


def dirs(S):
    return {tuple(sorted((x^y,x^z,y^z))) for x,y,z in combinations(S,3)}


def orbits(m, prime):
    q = 1<<m
    def mul(a,b):
        z = 0
        while b:
            if b&1:
                z ^= a
            a <<= 1
            if a&q:
                a ^= prime
            b >>= 1
        return z
    assert all(len({mul(a,b) for b in range(q)})==q for a in range(1,q))
    P={tuple(sorted((a,b,a^b))) for a,b in combinations(range(1,q),2)}
    label={}
    sizes=[]
    for D in sorted(P):
        if D in label:
            continue
        O={tuple(sorted(mul(a,b) for b in D)) for a in range(1,q)}
        assert O<=P and not any(z in label for z in O)
        for z in O:
            label[z]=len(sizes)
        sizes.append(len(O))
    return label, sizes


def intersection_counts():
    for m,prime in [(4,0x13),(5,0x25),(6,0x43)]:
        L,S=orbits(m,prime)
        q=1<<m
        for D in L:
            j=Counter(len(set(D)&set(E)) for E in L)
            assert j[0]==(q-4)*(q-8)//6 and j[1]==3*(q-4)//2
            counts=Counter(L[E] for E in L if len(set(D)&set(E))==1)
            assert max(counts.values())<=9
        print(f"m={m}: {len(L)} direction planes, {len(S)} scalar orbits")


def transforms_and_packing():
    m=8
    L,S=orbits(m,0x11b)
    r=Random(564)
    perm=list(range(m))
    r.shuffle(perm)
    T=lambda x: sum(((x>>i)&1)<<j for i,j in enumerate(perm))
    used=set()
    packed=[]
    for _ in range(5000):
        U={0}
        while len(U)<8:
            a=r.randrange(1<<m)
            U|={a^x for x in U}
        D=sorted(dirs(U))
        labels=[{L[p], L[tuple(sorted(map(T,p)))]} for p in D]
        tags=set().union(*labels)
        if len(tags)!=sum(map(len,labels)) or used&tags:
            continue
        packed.append((D,labels))
        used|=tags
    assert len(packed)>=2
    for i,(D,labels) in enumerate(packed):
        names={tag:j for j,tag in enumerate(sorted(set().union(*labels)))}
        rows=[sum(1<<names[t] for t in tags) for tags in labels]
        # Arbitrary deterministic per-plane bit; if the two query indices
        # coincide the combiner uses that bit once, not twice.
        offset=[(min(p)*max(p)).bit_count()%2 for p in D]
        types=Counter(sum((((a&row).bit_count()%2)^b)<<j
                          for j,(row,b) in enumerate(zip(rows,offset)))
                      for a in range(1<<len(names)))
        assert len(types)==128 and len(set(types.values()))==1
        print(f"reused orbit table: space {i+1}, {len(names)} independent "
              "seed bits, all 128 plane patterns equally frequent")


if __name__=='__main__':
    intersection_counts()
    transforms_and_packing()
