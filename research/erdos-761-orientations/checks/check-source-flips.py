from itertools import product

def acyclic(vertices, edges):
    remain=set(vertices)
    while remain:
        heads={v for u,v in edges if u in remain and v in remain}
        sources=remain-heads
        if not sources:
            return False
        remain-=sources
    return True

total=0
for n, es in [
    (4,[(0,1),(1,2),(2,0),(2,3)]),
    (4,[(u,v) for u in range(4) for v in range(u)]),
    (6,[(0,1),(1,2),(2,0),(2,3),(3,4),(4,5),(5,3)])]:
    for mask in product(range(2),repeat=len(es)):
        arcs=[e if bit else e[::-1] for bit,e in zip(mask,es)]
        sources=set(range(n))-{v for _,v in arcs}
        for colors in product(range(2),repeat=n):
            bad=[e for e in arcs if colors[e[0]]==colors[e[1]]]
            if not acyclic(range(n),bad):
                continue
            clean_sources=sorted(sources-{v for e in bad for v in e})
            for flips in product(range(2),repeat=len(clean_sources)):
                col=list(colors)
                for v,flip in zip(clean_sources,flips):
                    col[v]^=flip
                assert acyclic(range(n),[e for e in arcs if col[e[0]]==col[e[1]]])
                total+=1
print(total,'conditional source-flip outcomes checked')
