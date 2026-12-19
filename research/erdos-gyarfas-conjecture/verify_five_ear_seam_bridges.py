#!/usr/bin/env python3
"""Replay physical splices and the seam gain intervals (not a proof audit)."""
import random
from itertools import product


def template(k):
    n = 2*k+2
    ears = [[2*i,n+2*i,n+2*i+1,2*i+3] for i in range(k)]

    def zig(a,b):
        p = []
        for e in ears[a:b]:
            p.extend(e)
        return p

    right = [list(range(n-1))]
    for t in range(1,k+1):
        right.append(list(range(2*(k-t)))+zig(k-t,k)+[2*k])
    both = [p[1:] for p in right[:-1]]+[[1]+right[-1]]
    full = [list(range(n))]
    for t in range(2,k+1):
        full.append(zig(0,t)+list(range(2*t+2,n)))
    reflect = {i:n-1-i for i in range(n)}
    reflect.update({n+i:2*n-3-i for i in range(2*k)})
    left = [[reflect[v] for v in reversed(p)] for p in right]
    all_edges = {frozenset(e) for p in [list(range(n)),*ears] for e in zip(p,p[1:])}
    for p in right+both+full+left:
        assert len(p)==len(set(p)) and all(frozenset(e) in all_edges for e in zip(p,p[1:]))
    assert [len(p)-1 for p in full]==list(range(2*k+1,4*k,2))
    assert [len(p)-1 for p in both]==list(range(2*k-1,4*k-2,2))+[4*k+1]
    return full,right,left,both,all_edges


def one(sizes, selected, rng):
    r=len(sizes)
    edges=set()
    portions=[]
    nextid=0
    for k in sizes:
        fs,rs,ls,bs,es=template(k)
        conv=lambda p:[v+nextid for v in p]
        portions.append([[conv(p) for p in ps] for ps in (fs,rs,ls,bs)])
        edges.update(frozenset(v+nextid for v in e) for e in es)
        nextid+=4*k+2

    def join(a,b,l):
        nonlocal nextid
        p=[a]+list(range(nextid,nextid+l-1))+[b]
        nextid+=l-1
        edges.update(frozenset(e) for e in zip(p,p[1:]))
        return p

    pieces=[]
    extra=0
    for i,ps in enumerate(portions):
        j=(i+1)%r
        prev,here=selected[i-1],selected[i]
        k=sizes[i]
        run=ps[prev*2+here]
        if not prev and not here and k==3 and rng.randrange(2)==0:
            rim=ps[0][0]
            ext=join(rim[1],rim[6],5)
            o=rim[0]
            run=[*run,[o,o+8,o+9,o+3,o+4,o+5,o+11,o+10,o+2,
                       *ext,o+7]]
            extra+=1
        pieces.append(run)
        a=ps[0][0][-1]
        b=portions[j][0][0][0]
        old=join(a,b,3)
        if here:
            pieces.append([join(ps[1][0][-1],portions[j][2][0][0],5)])
        else:
            sp=[old]
            if rng.randrange(2)==0:
                sp.append([a,*join(old[1],old[2],5),b])
                extra+=1
            pieces.append(sp)

    degrees=[0]*nextid
    for e in edges:
        assert len(e)==2
        for v in e: degrees[v]+=1
    assert max(degrees)<=3
    bylength={0:[]}
    for piece in pieces:
        stage={}
        for length,route in bylength.items():
            for p in piece:
                if route: assert route[-1]==p[0]
                stage[length+len(p)-1]=route[:-1]+p if route else p
        bylength=stage
    n=2*sum(sizes)+4*r
    for l,p in bylength.items():
        assert p[0]==p[-1] and len(set(p[:-1]))==l==len(p)-1
        assert all(frozenset(e) in edges for e in zip(p,p[1:]))
    attained={(l-n)//2 for l in bylength if l%2==n%2}
    cap=sum(k-1 for k in sizes)+2*(sum(selected)+extra)
    if all(selected):
        expected=set(range(0,cap+1,2))
        if cap!=2*r: expected.discard(cap-1)
    else:
        expected=set(range(0,cap+1,2))
    assert expected <= attained, (sizes,selected,expected,attained)
    return len(bylength)


def full_circular_spectrum(sizes):
    # Suppress only degree-two interiors of ears and seam channels.
    # Each simple cycle of this weighted simple graph lifts uniquely.
    f=[0]
    for k in sizes: f.append(f[-1]+2*k+2)
    adj=[[] for _ in range(f[-1])]
    def edge(a,b,w):
        adj[a].append((b,w)); adj[b].append((a,w))
    for i,k in enumerate(sizes):
        o=f[i]; nxt=f[(i+1)%len(sizes)]
        for j in range(2*k+1): edge(o+j,o+j+1,1)
        for j in range(k): edge(o+2*j,o+2*j+3,3)
        edge(o+2*k+1,nxt,3)
        edge(o+2*k,nxt+1,5)
    lengths=set()
    for lo in range(len(adj)):
        def dfs(v,first,seen,length):
            for u,w in adj[v]:
                if u==lo:
                    if first < v: lengths.add(length+w)
                elif u>lo and not seen>>u&1:
                    dfs(u,first,seen|(1<<u),length+w)
        for u,w in adj[lo]:
            if u>lo: dfs(u,u,(1<<lo)|(1<<u),w)
    return lengths


def sharp_port_types(rng):
    marked=set()
    fixtures=0
    for n in range(12,241,4):
        P=1<<n.bit_length()
        m=P//4-1
        r=n//2-P//4
        if not 1<=r<=m: continue
        for _ in range(60):
            cuts=[0,*sorted(rng.sample(range(1,m),r-1)),m]
            return_sizes=[b-a for a,b in zip(cuts,cuts[1:])]
            gap=[0]*r
            for _ in range(2): gap[rng.randrange(r)]+=1
            x=0
            L=[];R=[];U=[];expected={}
            def put(a,b,tag):
                k=frozenset((a%n,b%n))
                if min((a-b)%n,(b-a)%n)==5:
                    expected[k]=tag
            for k,u in zip(return_sizes,gap):
                a=x; b=x+2*k+1
                L.append(a+1);R.append(b-1);U.append(list(range(b+1,b+1+u)))
                if k==3: put(a+1,b-1,"size3")
                x=b+1+u
            assert x==n
            for i in range(r):
                j=(i+1)%r; u=gap[i]; k=return_sizes[i]; l=return_sizes[j]
                if u==2: put(R[i],L[j],"ordinary outer")
                if u==1 and k==1: put(L[i],L[j],"gap4")
                if u==1 and l==1: put(R[i],R[j],"gap4")
                if u==0 and k==l==1: put(L[i],R[j],"gap3")
                if u and k==2: put(L[i],U[i][0],"uncovered")
                if u and l==2: put(U[i][-1],R[j],"uncovered")
                if U[i-1] and U[i] and k==1:
                    put(U[i-1][-1],U[i][0],"two uncovered")
            free=set(L+R+sum(U,[]))
            actual={frozenset((x,(x+5)%n)) for x in free if (x+5)%n in free}
            assert actual==set(expected),(n,return_sizes,gap,actual,expected)
            fixtures+=1
            marked.update(expected.values())
    assert len(marked)==6
    return fixtures


def main():
    for k in range(1,101): template(k)
    rng=random.Random(2238)
    cases=cycles=0
    for r in range(1,10):
        for i in range(110):
            sizes=[rng.randrange(1,9) for _ in range(r)]
            selected=tuple(bool(rng.randrange(2)) for _ in range(r))
            cycles+=one(sizes,selected,rng)
            cases+=1
    for r in range(1,8):
        for sizes in product(range(1,5),repeat=r):
            if sum(sizes)%2: continue
            n=2*sum(sizes)+4*r
            cap=sum(sizes)+r
            if (n+2*(cap-1))%8==0: assert r%4==3
    sharp=sharp_port_types(rng)
    print(f"Verified all six sharp free-port geometries in {sharp} layouts.")
    hole_cases=[(1,1,2),(1,2,1),(2,1,1),(3,4,5)]
    for sizes in hole_cases:
        n=2*sum(sizes)+12
        P=1<<n.bit_length()
        lengths=full_circular_spectrum(sizes)
        assert n==min(x for x in lengths if x%4==0)
        assert P-2 in lengths and P+2 in lengths and 2*n in lengths
        assert all(x&(x-1) for x in lengths)
    print(f"Enumerated full weighted cycle spectra in {len(hole_cases)} hole fixtures.")
    print(f"Verified {cycles} physical cycles in {cases} glued scaffolds "
          "and 100 run templates; checked the circular residue.")


if __name__=='__main__': main()
