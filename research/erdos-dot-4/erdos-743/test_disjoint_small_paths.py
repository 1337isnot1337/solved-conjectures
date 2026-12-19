"""Walecki-based packings with pairwise disjoint small-tree vertex sets."""
from itertools import combinations

def build(n):
    h=(n-1)//2
    assert n==2*h+1
    offsets=[0]+[t*d for d in range(1,h) for t in (-1,1)]+[-h]
    cs={i:[2*h]+[(i+d)%(2*h) for d in offsets]+[2*h] for i in range(h)}
    L=0; chosen={}
    for e in range(1,h+1):
        if L+e+1>h:break
        i=L+(e+1)//2
        c=cs.pop(i)
        assert sorted(c[1:e+2])==list(range(L,L+e+1))
        chosen[e]=(c[1:e+2],c[e+1:]+c[1:2])
        # Include all remaining edges around the original cycle.
        L+=e+1
    a=len(chosen)
    for e,i in zip(range(a+1,h+1),sorted(cs)):
        c=cs[i];chosen[e]=(c[:e+1],c[e:])
    seen=set();packing={}
    for e,(p,q) in chosen.items():
        assert len(set(p))==len(p)==e+1
        assert len(set(q))==len(q)==n-e+1
        for path in (p,q):
            assert len(path) not in packing
            packing[len(path)]=path
            for u,v in zip(path,path[1:]):
                f=tuple(sorted((u,v)))
                assert f not in seen
                seen.add(f)
    assert seen==set(combinations(range(n),2))
    assert set(packing)==set(range(2,n+1))
    assert len({v for k in range(2,a+2) for v in packing[k]})==sum(range(2,a+2))
    return a

if __name__=='__main__':
    for n in range(5,202,2):
        a=build(n)
        assert (a+1)*(a+2)//2-1 <= (n-1)//2 < (a+2)*(a+3)//2-1
    print('99 odd orders 5..201: complete path decompositions, disjoint small supports and count verified.')
    for n in (101,201,401,801):print(n,build(n))
