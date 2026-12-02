from itertools import combinations, product, permutations
from functools import cache
n=5
pairs=list(combinations(range(n),2))
triangles=list(combinations(range(n),3))
idx={e:i for i,e in enumerate(pairs)}
def code(a,b):return idx[tuple(sorted((a,b)))]
def edge(mask,a,b):return bool(mask>>code(a,b)&1)
def masks(n):
    def extend(prefix,maximum):
        if len(prefix)==n:
            yield tuple(prefix)
        else:
            for x in range(maximum+2):
                yield from extend(prefix+[x], max(maximum,x))
    return extend([0],0)
colours=sorted(masks(n),key=max)
allowed={c:sum(1<<j for j,(a,b) in enumerate(pairs) if c[a]!=c[b]) for c in colours}
checked=0
for g in range(1<<len(pairs)):
    proper=[c for c in colours if g&~allowed[c]==0]
    chi=min(1+max(c) for c in proper)
    clique=max(mask.bit_count() for mask in range(1<<n) if all(edge(g,a,b) for a,b in pairs if mask>>a&1 and mask>>b&1))
    for c in proper:
        terminal=not any(len({c[a],c[b],c[d]})==3 and sum(edge(g,x,y) for x,y in [(a,b),(b,d),(a,d)])==1 for a,b,d in triangles)
        if terminal:
            assert chi==clique
            checked+=1
print('verified',checked,'terminal labelled graph/partition pairs')
# D represented by a mask of presence and one of directions:
# bit 1 of rev represents direction from larger to smaller.
@cache
def valid(g,rev):
    arcs=[(b,a) if rev>>j&1 else (a,b) for j,(a,b) in enumerate(pairs) if g>>j&1]
    cyclic=set()
    for mask in range(1<<n):
        if mask.bit_count()<3:continue
        rest=mask
        while rest:
            head=0
            for a,b in arcs:
                if rest>>a&1 and rest>>b&1:
                    head|=1<<b
            if head==rest:
                cyclic.add(mask);break
            rest=head
    return sum(1<<mask for mask in range(1<<n) if mask not in cyclic and (31^mask) not in cyclic)
tested=0
for g in range(1<<len(pairs)):
    c=next(c for c in colours if g&~allowed[c]==0)
    triple=next(((a,b,d) for a,d in pairs for b in range(n) if len({c[a],c[b],c[d]})==3 and edge(g,a,d) and not edge(g,a,b) and not edge(g,b,d)),None)
    if triple is None: continue
    a,b,d=triple
    current=g
    while True:
        rev=current
        x,z=(d,a) if (rev>>code(a,d))&1 else (a,d)
        left=valid(g | (1<<code(x,b)), rev | ((1<<code(x,b)) if x>b else 0))
        right=valid(g | (1<<code(b,z)), rev | ((1<<code(b,z)) if b>z else 0))
        assert valid(g,rev)==left|right
        tested+=1
        if not current:break
        current=(current-1)&g
print('verified exact unions of all two-colourings on',tested,'nonterminal oriented labelled graphs')
