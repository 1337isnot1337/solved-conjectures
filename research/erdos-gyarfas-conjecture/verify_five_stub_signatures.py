
"""Coverage over selected five-stub replacements, not a graph-realizability test."""
from collections import defaultdict
from itertools import combinations, permutations

GADGETS = (
    (7, ((0,1),(0,2),(1,3),(2,5),(3,6),(4,5),(4,6),(5,6))),
    (7, ((5,0),(0,6),(5,1),(1,2),(2,6),(5,3),(3,4),(4,6))),
    (7, ((5,0),(0,1),(1,5),(6,2),(2,3),(3,6),(5,4),(4,6))),
    (5, ((0,1),(1,2),(2,3),(3,4),(4,0))),
)
POWERS = (4, 8, 16, 32)


def ordered_pair(a, b):
    return tuple(sorted((a,b)))


def visits(n, edges, slots):
    adj = [set() for _ in range(n)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)

    def walk(here, goal, seen):
        if here == goal:
            yield seen, seen.bit_count() - 1
            return
        for v in adj[here]:
            if not seen >> v & 1:
                yield from walk(v, goal, seen | (1 << v))

    for a,b in combinations(range(5),2):
        for seen,d in walk(slots[a],slots[b],1 << slots[a]):
            yield a,b,seen,d


def tests():
    path = ((0, 1), (0, 2))
    for middle in range(5):
        rest = [i for i in range(5) if i != middle]
        for a in rest[1:]:
            slots = tuple(0 if i == middle else 1 if i in (rest[0], a) else 2
                          for i in range(5))
            yield 3, path, slots
    for n,edges in GADGETS:
        for slots in permutations(range(5)):
            yield n,edges,slots


coverage = defaultdict(int)
number_tests = 0
for i,(n,edges,slots) in enumerate(tests()):
    number_tests += 1
    bit = 1 << i
    rows = list(visits(n,edges,slots))
    for a,b,_,d in rows:
        for power in POWERS:
            if (length := power-2-d) >= 1:
                coverage[(((a,b),),length)] |= bit
    for (a,b,S,d),(c,e,T,f) in combinations(rows,2):
        if S & T:
            continue
        flips = (tuple(sorted((ordered_pair(a,c),ordered_pair(b,e)))),
                 tuple(sorted((ordered_pair(a,e),ordered_pair(b,c)))))
        for pairing in flips:
            for power in POWERS:
                if (length := power-4-d-f) >= 2:
                    coverage[(pairing,length)] |= bit

masks = defaultdict(set)
for signature, mask in coverage.items():
    masks[mask].add(signature)
keys = tuple(masks)
full = (1 << number_tests)-1
assert full not in masks
assert not any(a | b == full for a,b in combinations(keys,2))

covers = set()
for i,a in enumerate(keys):
    for j in range(i+1,len(keys)):
        missing = full ^ (a | keys[j])
        for k in range(j+1,len(keys)):
            z = keys[k]
            if z & missing == missing:
                covers.add(frozenset((a,keys[j],z)))

target = set()
for a,b in combinations(range(5),2):
    pairing = ((a,b),)
    short = coverage[(pairing,2)]
    even = coverage[(pairing,4)]
    assert even == coverage[(pairing,12)] == coverage[(pairing,28)]
    early = coverage[(pairing,1)]
    odd = coverage[(pairing,5)]
    assert odd == coverage[(pairing,13)] == coverage[(pairing,29)]
    target.add(frozenset((short,even,early)))
    target.add(frozenset((short,even,odd)))
    for mask in (short,even,early,odd):
        assert all(p == pairing for p,_ in masks[mask])
    assert {e for _,e in masks[short]} == {2}
    assert {e for _,e in masks[even]} == {4,12,28}
    assert {e for _,e in masks[early]} == {1}
    assert {e for _,e in masks[odd]} == {5,13,29}

assert covers == target
assert (number_tests, len(coverage), len(masks), len(covers)) == (495,425,180,20)
print(number_tests, "tests;", len(masks), "masks;", len(covers), "three-mask covers")
