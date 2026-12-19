#!/usr/bin/env python3
"""Physical checks of the layer-flux permutation formula and K3,3 rectangle signs."""
from itertools import combinations, product
from random import Random


def sign(seq):
    return (-1)**sum(a>b for a,b in combinations(seq,2))


def matching_maps(allowed,left,right):
    p={}
    def visit(remaining,unused):
        if not remaining:
            yield dict(p)
            return
        a=min(remaining,key=lambda x:len(allowed[x]&unused))
        for b in sorted(allowed[a]&unused):
            p[a]=b
            yield from visit(remaining-{a},unused-{b})
            del p[a]
    return visit(set(left),set(right))


def check_interval(w,d,allowed,A,B0):
    N=w*d
    B={(d-1)*w+y for y in B0}
    left=set(range(N))-B
    right=set(range(N))-A
    pad=dict(zip(sorted(B),sorted(A)))
    seen={}
    for p in matching_maps(allowed,left,right):
        traces=[]
        used=set()
        for a in sorted(A):
            path=[a]
            while path[-1] not in B:
                v=path[-1]
                u=p[v]
                assert u//w==v//w+1
                path.append(u)
            assert len(path)==d and not set(path)&used
            traces.append(path[-1])
            used.update(path)
        assert set(traces)==B
        for i in range(N):
            if i not in used:
                assert p[i]==i
        full=p|pad
        x=sign([full[i] for i in range(N)])
        y=sign([pad[b] for b in traces])
        assert x==(-1)**(len(A)*(d-1))*y
        seen[tuple(traces)]=x
    return seen


def intervals():
    rng=Random(296)
    cases=multi=opposite=0
    for j in range(320):
        w=rng.randrange(2,5)
        d=rng.randrange(1,5)
        N=w*d
        allowed=[{i} for i in range(N)]
        for i in range(N-w):
            allowed[i]|={(i//w+1)*w+b for b in rng.sample(range(w),rng.randrange(1,min(3,w)+1))}
        c=rng.randrange(w+1)
        A=set(rng.sample(range(w),c))
        B=set(rng.sample(range(w),c))
        res=check_interval(w,d,allowed,A,B)
        cases+=bool(res)
        if len(res)>1:
            multi+=1
        if len(set(res.values()))==2:
            assert c>=2
            opposite+=1
    allowed=[{0,2,3},{1,2,3},{2},{3}]
    assert len(set(check_interval(2,2,allowed,{0,1},{0,1}).values()))==2
    assert cases and multi and opposite
    return cases,multi,opposite


def residues():
    count=0
    for p in product((0,1),repeat=9):
        cols=[(p[j]+p[3+j])%2 for j in range(3)]
        i,j=next((x,y) for x,y in combinations(range(3),2) if cols[x]==cols[y])
        spare=next(x for x in range(3) if x not in (i,j))
        chosen={(0,i),(1,j),(2,spare)}
        toggle={(0,i),(0,j),(1,i),(1,j)}
        paths={}
        color=[0,0,0,1,1,1]
        for a in range(3):
            for b in range(3):
                w=[a]
                for _ in range(2*p[3*a+b]):
                    w.append(len(color))
                    color.append(1-color[w[-2]])
                w.append(3+b)
                assert all(color[x]!=color[y] for x,y in zip(w,w[1:]))
                paths[a,b]=w
        def lift(cs):
            m={}
            for arm,verts in paths.items():
                pairs=zip(verts[::2],verts[1::2]) if arm in cs else zip(verts[1:-1:2],verts[2:-1:2])
                for a,b in pairs:
                    if color[a]:
                        a,b=b,a
                    assert not color[a] and color[b] and a not in m
                    m[a]=b
            assert len(m)*2==len(color) and len(set(m.values()))==len(m)
            return m
        m1,m2=lift(chosen),lift(chosen^toggle)
        assert sign([m1[i] for i in sorted(m1)])==-sign([m2[i] for i in sorted(m2)])
        assert sum(len(paths[x])-1 for x in toggle)%4==0
        count+=1
    return count


if __name__=="__main__":
    a,b,c=intervals()
    print(f"{a} nonempty interval matching fibres, {b} with multiple endpoint permutations, "
          f"{c} with opposite parities; {residues()} odd-arm residue patterns")
