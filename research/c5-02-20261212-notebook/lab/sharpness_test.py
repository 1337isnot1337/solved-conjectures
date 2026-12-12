# Extra construction check. Index originals 0..24, horizontal 25..44, vertical 45..64.
from itertools import combinations
def path(i,j):
    return (i*5+j,45+i*5+j,(i+1)*5+j)
def bits(v):
    return sum(1<<i for i in set(v))
seams={frozenset([j,24-j]) for j in range(5)}
grid=set()
for i in range(5):
    for j in range(4):
        v,w=j+5*i,25+4*i+j
        grid|={frozenset([v,w]),frozenset([v+1,w])}
for i in range(4):
    for j in range(5):
        v,w,x=path(i,j)
        grid|={frozenset([v,w]),frozenset([x,w])}
assert len(grid)==80
rows=[]
for r in range(5):
    row=[5*r+x for x in range(5)]+[25+4*r+x for x in range(4)]
    cycles=[]
    for j in range(5):
        route=[5*r+j]
        for y in reversed(range(r)):
            v,w,x=path(y,j)
            route.extend([w,v])
        route.append(24-j)
        for y in reversed(range(r,4)):
            v,w,x=path(y,4-j)
            route.extend([w,v])
        x=4-j
        while x!=j:
            x2=x+(1 if x<j else -1)
            route.extend([25+4*r+min(x,x2),5*r+x2])
            x=x2
        assert route[0]==route[-1] and len(set(route))==len(route)-1
        pieces=[frozenset([a,b]) for a,b in zip(route,route[1:])]
        assert len(pieces)%2 and set(pieces)<=grid|seams and len(set(pieces)&seams)==1
        cycles.append(bits(route))
    rows.append((bits(row),cycles))
count=0
for x in combinations(range(65),4):
    blocked=bits(x)
    assert any(not r&blocked and any(not cycle&blocked for cycle in C) for r,C in rows)
    count+=1
print(count, "four-vertex deletions covered by 25 odd cycles")
