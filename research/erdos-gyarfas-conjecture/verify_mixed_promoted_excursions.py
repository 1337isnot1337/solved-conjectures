"""Check physical near-branch closures after the equal-length promotion."""
from itertools import pairwise,product
from verify_saturated_strip_excursions import cap,reflect
V=("branch",)


def prefix(a,p):
    return [V]+[(a,t) for t in range(1,p+1)]


def rail_vertices(a,sign,k):
    return [(a,"L",k),(a,"R",k)] if sign else [(a,"R",k),(a,"L",k)]


def candidate_path(a,sign,k,m,kind,wants_l,q):
    p=(1 if sign else 2)+2*k
    names=rail_vertices(a,sign,k)
    early=(wants_l==sign)
    assert names[int(not early)][1]==("L" if wants_l else "R")
    if kind=="direct":
        return prefix(a,p)+names[:1 if early else 2]
    c=k+1
    first=prefix(a,p+2)[:-1]
    translated=[]
    for v in reversed(cap(m-c,q)):
        y=reflect(v,m)
        if isinstance(y,int):translated.append((a,y+(1 if sign else 2)))
        else:translated.append(rail_vertices(a,sign,y[1])[y[0]=="R"])
    return first+translated+list(reversed(names))[0:2 if early else 1]


def run(B,r,sa,sb,ka,kb):
    m=3*B+6
    A=candidate_path("A",sa,ka,m,"direct",True,0)
    C=candidate_path("C",sb,kb,m,"direct",False,0)
    x,y=A[-1],C[-1]
    outside=[x,*[("outside",j) for j in range(2*r-2)],y]
    length=2*r-1+len(A)+len(C)-2
    early_a=sa # positive source: earlier L
    early_b=not sb        # negative destination: earlier R
    sA,sC=(4 if early_a else 2),(4 if early_b else 2)
    opts=[]
    for ta,tc in ((True,False),(False,True),(True,True)):
        L=length+ta*sA+tc*sC
        if L%4==0:
            opts.append((L,ta,tc))
    if not opts:
        assert early_a and early_b and length%4==2
        return False
    L,ta,tc=min(opts)
    P=1<<(L-1).bit_length()
    q=(P-L)//4
    a1=candidate_path("A",sa,ka,m,"cap" if ta else "direct",True,q if ta else 0)
    c1=candidate_path("C",sb,kb,m,"cap" if tc else "direct",False,q if tc and not ta else 0)
    assert a1[-1]==x and c1[-1]==y
    old=list(reversed(c1))+a1[1:]
    cycle=outside+old[1:-1]
    def ed(p):
        return {frozenset(z) for z in pairwise(p)}
    es=ed(outside)
    for a,s in (("A",sa),("C",sb)):
        es|=ed(prefix(a,2*m+5))
        for k in range(m):
            p=(1 if s else 2)+2*k
            es|=ed([(a,p),*rail_vertices(a,s,k),(a,p+3)])
    assert len(cycle)==len(set(cycle))==P
    assert all(frozenset(z) in es for z in pairwise(cycle+[cycle[0]]))
    return True


def main():
    yes=no=0
    for B in range(2,12):
        for r,a,b,i,j in product(range(1,B+1),(False,True),(False,True),range(B-1),range(B-1)):
            z=run(B,r,a,b,i,j)
            yes+=z
            no+=not z
    print(f"Checked {yes} explicit mixed-orientation dyadic closures and {no} parity-exception fixtures.")


if __name__=="__main__":
    main()
