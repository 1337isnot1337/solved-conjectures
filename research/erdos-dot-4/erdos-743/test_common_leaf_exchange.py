"""Search for local traps in exact tree packings under two-edge trades."""
from test_full_donor_stars import packings,signature,tree
from itertools import combinations
from functools import cache

@cache
def typ(edges):
    if not tree(edges): return None
    ren={v:i for i,v in enumerate(sorted({u for e in edges for u in e}))}
    return signature(len(ren),[(ren[a],ren[b]) for a,b in edges])

def moves(P):
    T=tuple(map(typ,P))
    for i,j in combinations(range(len(P)),2):
        a,b=P[i],P[j]
        for x in a:
            for y in b:
                c=tuple(sorted((set(a)-{x})|{y}))
                if typ(c)!=T[i]: continue
                d=tuple(sorted((set(b)-{y})|{x}))
                if typ(d)!=T[j]: continue
                Q=P[:i]+(c,)+P[i+1:j]+(d,)+P[j+1:]
                yield Q

def normalize(P):
    return tuple(tuple(sorted(es)) for es in P)

def profile(P,n):
    return tuple(sum(all(v not in e for e in es) for es in P) for v in range(n))

def traps(n):
    first=closed=None
    for j,p in enumerate(packings(n),1):
        P=normalize(p)
        D=min(profile(P,n))
        if D==0: continue
        qs=list(moves(P))
        if first is None and all(min(profile(q,n))>=D for q in qs):
            first=(P,profile(P,n),len(qs))
        if not qs:
            closed=(P,profile(P,n))
            break
    return j,first,closed

if __name__=='__main__':
    for n in (4,5,6):
        print(n,traps(n),flush=True)

def trace(start,n,ceiling):
    from collections import deque
    seen={start:None}
    todo=deque([start])
    while todo:
        p=todo.popleft()
        if min(profile(p,n))==0:
            trail=[p]
            while seen[trail[-1]] is not None: trail.append(seen[trail[-1]])
            return trail[::-1]
        for q in moves(p):
            if q not in seen and min(profile(q,n))<=ceiling:
                seen[q]=p;todo.append(q)

if __name__=='__main__':
    _,(P,pr,k),_=traps(6)
    witness=trace(P,6,1)
    assert len(witness)==3
    for Q in witness:
        print('plateau witness', Q, profile(Q,6),flush=True)

    for n in (7,8,12,25):
        base={Q for Q in moves(P)}
        def grow(p):
            for k in range(6,n):
                p=(tuple((i,k) for i in range(k)),)+p
            return p
        G=grow(P)
        assert set(moves(G))=={grow(q) for q in base}
        assert profile(G,n)[:6]==pr and min(profile(G,n)[6:])>=5
        assert min(profile(grow(witness[-1]),n))==0
        print('frozen-star lift',n,len(base),'legal swaps, plateau witness verified',flush=True)
