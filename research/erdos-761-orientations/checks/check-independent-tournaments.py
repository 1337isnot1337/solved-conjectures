from itertools import combinations
from random import Random
from math import isqrt
rng=Random(713761)
def pair(a,b):return tuple(sorted((a,b)))
def trial(nblocks):
    n=5*nblocks
    e={pair(a,b) for a,b in combinations(range(n),2) if a//5!=b//5 or (a-b)%5 in (1,4)}
    # Joining the odd cycles gives exactly 3 colours per block.
    s=3*nblocks
    j=max(h for h in range(1,s+1) if h*(h-1)<=s-2)
    U=set(range(n)); past=[]; used=set(); pivots=0
    dict_arcs={}; assigned={}
    c=[rng.randrange(3) for _ in range(n)]
    order=list(range(n)); rng.shuffle(order)
    pos={v:i for i,v in enumerate(order)}
    def passes(a,b):
        return c[a]!=c[b] or pos[a]<pos[b]
    for a,b in e:
        assigned[a,b]=(a,b) if (pos[a]<pos[b] if c[a]==c[b] else rng.randrange(2)) else (b,a)
    for r in range(j):
        b=rng.choice(sorted(U))
        available={edge for edge in e-used if set(edge)<=U}
        marked={x for x in U-{b} if pair(b,x) in available}
        for x in marked:
            ed=pair(b,x); dict_arcs[ed]=(ed,assigned[ed]);used.add(ed)
        unmarked=U-marked-{b}
        while True:
            choices=[ed for ed in sorted(available) if set(ed)<=unmarked]
            if not choices:break
            ed=rng.choice(choices)
            a,z=assigned[ed]
            options=[(a,(a,b)),(z,(b,z))]
            legal=[o for o in options if passes(*o[1])]
            assert legal
            x,arc=rng.choice(legal)
            assert ed not in used
            marked.add(x);unmarked.remove(x);used.add(ed);pivots+=1
            dict_arcs[pair(b,x)]=(ed,arc)
        past.append(b);U=marked
        assert U
        positions=list(combinations(past,2))+[(x,y) for x in past for y in U]
        bits=[dict_arcs[pair(x,y)][0] for x,y in positions]
        assert len(bits)==len(set(bits))
        assert all(passes(*dict_arcs[pair(x,y)][1]) for x,y in positions)
    return pivots
total=sum(trial(rng.randrange(2,13)) for _ in range(350))
print('350 order-compatible branches; checked all retained bits and spokes;',total,'virtual spokes')
