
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

# Fixed exterior bipartition: site 4 is opposite to sites 0..3.
def admissible(p, length):
    return length % 2 == any(4 in pair for pair in p)


bip = {mask for (p, e), mask in coverage.items() if admissible(p,e)}
bip_covers = set()
for a,b,c,d in combinations(bip,4):
    if a | b | c | d == full:
        bip_covers.add(frozenset((a,b,c,d)))


def profile(pairs, lengths):
    pairs = tuple(sorted(pairs))
    mask = coverage[(pairs,lengths[0])]
    expected = {(pairs,e) for e in lengths}
    assert {sig for sig in masks[mask] if admissible(*sig)} == expected
    return mask


even_tail = (4,12,28)
odd_tail = (3,11,27)
families = [set(),set(),set()]
for c in range(4):
    rest = [a for a in range(4) if a != c]
    edge = profile((ordered_pair(c,4),),(1,))
    families[0].add(frozenset((edge, *(profile((ordered_pair(c,a),),even_tail) for a in rest))))
    odd = profile((ordered_pair(c,4),),odd_tail)
    mixed = []
    for a in rest:
        side = ordered_pair(*(x for x in rest if x != a))
        mixed.append(profile((ordered_pair(a,4),side),odd_tail))
    for a,b in combinations(mixed,2):
        families[2].add(frozenset((edge,odd,a,b)))
for a,b in combinations(range(4),2):
    families[1].add(frozenset((profile(((a,4),),(1,)),
                               profile(((b,4),),(1,)),
                               profile(((a,b),),(2,)),
                               profile(((a,b),),even_tail))))
assert (len(bip),*[len(group) for group in families],len(bip_covers)) == (91,4,6,12,22)
assert bip_covers == set.union(*families)
print(len(bip), "bipartite masks;", len(bip_covers), "four-mask covers (4 + 6 + 12)")

# Remove masks requiring a direct terminal edge. A length-two signature here
# means a single same-color path, not two separate paths.
no_edge = sorted(bip - {coverage[(((c,4),),1)] for c in range(4)})
distance_two = {coverage[(((a,b),),2)] for a,b in combinations(range(4),2)}
assert all({sig for sig in masks[m] if admissible(*sig)} ==
           {sig for sig in masks[m] if admissible(*sig) and len(sig[0]) == 1 and sig[1] == 2}
           for m in distance_two)
counts = defaultdict(int)
for a,b,c,d,e in combinations(no_edge,5):
    group = (a,b,c,d,e)
    if a | b | c | d | e == full:
        counts[bool(distance_two.intersection(group))] += 1
assert (len(no_edge), counts[True], counts[False]) == (87,189,62)
print("No terminal edges:", sum(counts.values()), "five-mask covers;",
      counts[False], "without a length-two terminal path")
