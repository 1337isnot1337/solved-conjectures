#!/usr/bin/env python3
"""Construct the whole incidence cycle and count exact induced edges by intervals."""


def verify(q):
    s=4*(q//40)
    assert s>=8
    N=30*s*s
    p={x:(x+(1 if x%2 else -1) if (x+1)//2%2==0 else x)
       for x in range(1,s+1)}
    assert len(set(p.values()))==s
    low_col=list(range(1,s,2))
    up_col=low_col[1:]+low_col[:1]
    correction=sum(x*(p[x]-p[y]) for x,y in zip(low_col,up_col))
    x,z=1,0
    intervals={row:set() for row in p}

    def act(w):
        nonlocal x,z
        assert z not in intervals[x]
        intervals[x].add(z)
        b=z+x*(p[x]-p[w])
        assert x*p[x]+z==x*p[w]+b and x!=w
        x,z=w,b

    for idx,(u,w) in enumerate(zip(low_col,up_col)):
        for _ in range(N+(correction if idx==len(low_col)-1 else 0)):
            act(u+1)
            act(u)
        act(w)
    assert (x,z)==(1,0)

    bounds={}
    shift=q*q//2
    states=0
    for x,t in intervals.items():
        lo,hi=min(t),max(t)
        assert lo>=-4*s*s and hi<=N+4*s*s
        assert lo<=4*s*s and hi>=N-4*s*s
        assert hi-lo+1==len(t)
        assert 1<=lo+shift<=hi+shift<=q*q
        assert q*x+1<=lo+shift+x*p[x]<=hi+shift+x*p[x]<=x+q*q
        bounds[x]=(lo,hi)
        states+=len(t)
    assert sum(q*q-(q-1)*x for x in range(1,q+1))<q**3
    supported=0
    for x,(lo,hi) in bounds.items():
        for w,(lo2,hi2) in bounds.items():
            shift=x*(p[x]-p[w])
            supported+=max(0,min(hi,hi2-shift)-max(lo,lo2-shift)+1)
    length=2*states
    assert supported>=20*s**4
    chords=supported-length
    assert 4*chords>(s-4)*length and chords>=length
    return length,chords


if __name__=="__main__":
    for q in (80,119,120,159,160,199,200,240):
        length,chords=verify(q)
        print(f"q={q}: {length:,} cycle vertices, {chords:,} chords")
