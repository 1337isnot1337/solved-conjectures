"""Replay the two concrete shared-branch cap closures."""
from itertools import pairwise,product
from verify_saturated_strip_excursions import cap,reflect

BRANCH=("root",)


def prefix(a,n):
    return [BRANCH]+[(a,p) for p in range(1,n+1)]


def map_vertex(a,v):
    if isinstance(v,int):return (a,v+1)
    k,i=v
    return (a,k,i)


def cap_prefix(a,w,i,q):
    c=i+1
    p=prefix(a,2*c+1)[:-1]
    m=(w-3)//2
    return p+[map_vertex(a,reflect(v,m)) for v in reversed(cap(m-c,q))]


def case(B,r,wa,wc,pa,pc):
    ia,ic=(pa-1)//2,(pc-1)//2
    T=2*r+pa+pc+4
    using_c=T%4==0
    base=T if using_c else T+2
    P=1<<(base-1).bit_length()
    q=(P-base)//4
    assert (P-base)%4==0
    physical=[("A","L",ia),*[("outside",i) for i in range(2*r-2)],("C","R",ic)]
    if using_c:
        assert q<=(wc-4-pc)//2
        W=[("A",pa),*physical,("C",pc+3)]
        old=list(reversed(cap_prefix("C",wc,ic,q)))+prefix("A",pa)[1:]
    else:
        assert q<=(wa-4-pa)//2
        W=[("A",pa+3),("A","R",ia),*physical,("C","L",ic),("C",pc)]
        old=list(reversed(prefix("C",pc)))+cap_prefix("A",wa,ia,q)[1:]
    assert old[0]==W[-1] and old[-1]==W[0]
    c=W+old[1:-1]
    assert len(c)==len(set(c))==P
    E={frozenset(x) for x in pairwise(W)}
    for a,w in (("A",wa),("C",wc)):
        E.update(frozenset(x) for x in pairwise(prefix(a,w)))
        for pos in range(1,w-3,2):
            i=(pos-1)//2
            E.update(frozenset(x) for x in pairwise([(a,pos),(a,"L",i),(a,"R",i),(a,pos+3)]))
    assert all(frozenset(x) in E for x in pairwise(c+[c[0]]))
    return using_c


def main():
    count=second=0
    for B in range(1,13):
        for r,pa,pc in product(range(1,B+1),range(1,2*B+4,2),range(1,2*B+4,2)):
            second+=case(B,r,6*B+15,6*B+19,pa,pc)
            count+=1
    assert 0<second<count
    print(f"Verified {count} shared-branch dyadic closures, {second} using the receiving-arm cap.")


if __name__=="__main__":
    main()
