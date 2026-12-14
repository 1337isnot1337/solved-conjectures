from itertools import combinations, combinations_with_replacement
from functools import lru_cache

ports=[f'{a}{i}' for a in 'pq' for i in range(3)]
g={}
def link(x,y):
    g.setdefault(x,set()).add(y);g.setdefault(y,set()).add(x)
for i in range(3):
    for a,b in [('t',f'x{i}'),(f'x{i}',f'p{i}'),(f'p{i}',f's{i}'),(f's{i}',f'q{i}'),(f'q{i}',f'x{(i+1)%3}')]:
        link(a,b)
V=frozenset(g)
@lru_cache(None)
def pm(S):
    if not S:return True
    u=min(S)
    return any(pm(S-{u,v}) for v in g[u]&S)
assert all(pm(V-{p}) for p in ports)
P={}
for a,b in combinations(ports,2):
    found=set();compatible=set()
    def visit(u,S):
        if u==b:
            found.add(len(S)-1)
            if pm(V-S):compatible.add(len(S)-1)
            return
        for w in g[u]-S:visit(w,S|{w})
    visit(a,{a})
    assert {x%4 for x in compatible}=={0 if a[0]==b[0] else 2}
    assert found&{2,6}
    P[a,b]=found
for i in range(3):
    a=f'p{i}'
    assert {b for b in ports if b[0]=='q' and 4 not in P[a,b]}=={f'q{(i-1)%3}'}
F=set(map(frozenset,P.values()))
assert len(F)==4
for a,b in combinations_with_replacement(F,2):
    for total_exterior in (2,4,6,8):
        assert any(16-total_exterior-x in b or 8-total_exterior-x in b for x in a)
print('6 exposed-port matchings, 15 residue/multiplicity audits, 40 route-pair checks')
