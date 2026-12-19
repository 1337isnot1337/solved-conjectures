"""Exact tests for local dual certificates and plane-coordinate information sets."""
from itertools import combinations

def basespace(rows):
    U={0}
    for x in rows:
        U|={x^y for y in U}
    return frozenset(U)

def rref(rows):
    p={}
    for v in rows:
        while v:
            h=v.bit_length()-1
            if h not in p:
                p[h]=v
                break
            v^=p[h]
    return p

def dice(x,y):
    return (x&y).bit_count()%2

def all_small_codes():
    total=0
    codes={frozenset([0])}
    for _ in range(4):
        codes|={basespace([*C,x]) for C in codes for x in range(16)}
    for C in codes:
        dual={z for z in range(16) if all(not dice(z,c) for c in C)}
        for mask in range(16):
            for X in range(1,16):
                P={(c^mask)&X for c in C}
                bad=0 not in P and X not in P
                certificate=any(z & ~X==0 and not z.bit_count()%2 and dice(z,mask)
                                for z in dual)
                assert bad==certificate
                total+=1
    print(f"all {len(codes)} codes on 4 bits; {total} coset/block tests")

def plane_information_set():
    V=range(16)
    planes=sorted({tuple(sorted((x,y,x^y))) for x,y in combinations(V[1:],2)})
    idx={a:i for i,a in enumerate(planes)}
    checks=rref([sum(1<<i for i in range(0,35,2)),
                 sum(1<<i for i in range(0,35,3))])
    positions=[i for i in range(35) if i not in checks]

    def completion(free, rhs):
        z=free
        for p,H in sorted(checks.items()):
            bit=dice(z,H) ^ rhs.get(p,0)
            z |= bit<<p
        return z
    for rhsraw in range(4):
        rhs={p:(rhsraw>>i)&1 for i,p in enumerate(checks)}
        f0=completion(0,rhs)
        generators=[completion(1<<j,rhs)^f0 for j in positions]
        assert all(dice(f0,h)==rhs[p] for p,h in checks.items())
        assert all(not dice(g,h) for g in generators for h in checks.values())
        spaces=sorted({tuple(sorted(basespace((a,b,c)))) for a,b,c in combinations(V[1:],3)
                       if len(basespace((a,b,c)))==8})
        good=0
        for W in spaces:
            tag={idx[tuple(sorted((a,b,a^b)))] for a,b in combinations(W[1:],2)}
            if not tag&checks.keys():
                good+=1
                X=sum(1<<j for j in tag)
                assert len(rref(g&X for g in generators))==7
        assert good>=9
    print(f"35 direction coordinates, 2 constraints: {good}/{len(spaces)} "
          "three-spaces realize all 128 plane patterns for each right-hand side")

if __name__=='__main__':
    all_small_codes()
    plane_information_set()
