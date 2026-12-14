"""A necessary residue-only test of all mixed link/identification four-port splices."""
from itertools import combinations, permutations, product

PORTS = tuple(range(4))
PAIRS = tuple(combinations(PORTS, 2))
MATCHINGS = ((0, 5), (1, 4), (2, 3))

SPLICES = []
for perm in permutations(PORTS):
    mapped = tuple(PAIRS.index(tuple(sorted((perm[a], perm[b])))) for a, b in PAIRS)
    for links in range(1, 15):  # At least one link and at least one identification.
        two = [(i, mapped[i], (links >> a & 1) + (links >> b & 1))
               for i, (a, b) in enumerate(PAIRS)]
        four = [(*first, *(mapped[i] for i in second), links.bit_count())
                for first in MATCHINGS for second in MATCHINGS if first != second]
        SPLICES.append((two, four))
assert len(SPLICES) == 336


def possible(profile):
    for two, four in SPLICES:
        if any(any((x+y+d) % 4 == 0 for x, y in product(profile[a], profile[b]))
               for a, b, d in two):
            continue
        if any(any((sum(lengths)+d) % 4 == 0
                   for lengths in product(*(profile[i] for i in (a,b,c,e))))
               for a,b,c,e,d in four):
            continue
        return False
    return True


EXPECTED = ((0,0,48,128,60,12,1), (0,6,84,134,60,12,1), (2,12,96,136,60,12,1))
for colors, expected in zip(((0,0,0,0), (0,0,0,1), (0,0,1,1)), EXPECTED, strict=True):
    count = [0] * 7
    rigid = set()
    one_flexible = set()
    for mode in product(range(3), repeat=6):
        profile = []
        for (a,b), q in zip(PAIRS, mode, strict=True):
            parity = colors[a] ^ colors[b]
            profile.append((parity,parity+2) if q == 2 else (parity+2*q,))
        if not possible(profile):
            continue
        num = mode.count(2)
        count[num] += 1
        if num == 0:
            rigid.add(tuple(r[0] for r in profile))
        if num == 1:
            one_flexible.add(PAIRS[mode.index(2)])
    assert tuple(count) == expected
    if colors == (0,0,0,1):
        assert one_flexible == {(0,1), (0,2), (1,2)}
    if colors == (0,0,1,1):
        assert rigid == {(0,3,3,3,3,0), (2,1,1,1,1,2)}
    print(colors, count)

print("Same-color split; allowing adjacency among the induced ports:")
# In each half, ports 0,1 are old ports of the same color.  Ports 2,3
# are the internal endpoints of the two cut edges, matched by label.
def rigid_shores(colors):
    out = []
    for bits in product(range(2), repeat=6):
        residue = tuple((colors[a] ^ colors[b]) + 2 * q
                        for (a,b), q in zip(PAIRS, bits, strict=True))
        for mask in range(64):
            if any(mask >> i & 1 and residue[i] != 1 for i in range(6)):
                continue
            degree = [sum(mask >> i & 1 for i, pair in enumerate(PAIRS) if a in pair)
                      for a in PORTS]
            if max(degree) > 2 or mask.bit_count() >= 4:
                continue  # A bipartite four-port graph of maximum degree two
                          # with at least four edges is a forbidden four-cycle.
            valid = True
            for perm in permutations(PORTS):
                mapped = tuple(PAIRS.index(tuple(sorted((perm[a],perm[b]))))
                               for a,b in PAIRS)
                for links in range(1,15):
                    duplicates = [0] * 4
                    for i,(a,b) in enumerate(PAIRS):
                        if not (links >> a & 1 or links >> b & 1):
                            if mask >> i & 1 and mask >> mapped[i] & 1:
                                duplicates[a] += 1
                                duplicates[b] += 1
                    if max(duplicates) >= 2:
                        continue  # This splice might lower a merged degree below three.
                    d = links.bit_count()
                    ok_two = any((residue[i]+residue[mapped[i]] +
                                  (links >> a & 1)+(links >> b & 1)) % 4 == 0
                                 for i,(a,b) in enumerate(PAIRS))
                    ok_four = any((residue[a]+residue[b]+residue[mapped[c]]+
                                   residue[mapped[e]]+d) % 4 == 0
                                  for a,b in MATCHINGS for c,e in MATCHINGS
                                  if (a,b) != (c,e))
                    if not (ok_two or ok_four):
                        valid = False
                        break
                if not valid:
                    break
            if valid:
                out.append((residue, mask))
    return out


joined = []
for a,b in product(range(2), repeat=2):
    profiles = rigid_shores((0,0,a,b))
    assert len(profiles) == (16 if (a,b) == (1,1) else 0)
    for (left, left_edges), (right, right_edges) in product(profiles, repeat=2):
        if left[0] != right[0]:
            continue
        cross = 3-left[0]
        if all((left[PAIRS.index((i,k))]+1+right[PAIRS.index((j,k))]) % 4 == cross
               for k in (2,3) for i in (0,1) for j in (0,1)):
            joined.append((a,b,left,left_edges,right,right_edges))
assert joined == [(1,1,(0,3,3,3,3,0),0,(0,3,3,3,3,0),0)]
print("Unique combined profile:", joined[0])


# Permit edges among the ports in the 3-1 case. Check profiles with zero
# or one flexible pair; larger numbers already satisfy the theorem.
MAJORITY_EDGES = (2, 4, 5)  # pairs 03, 13, 23 are the only potential edges.
adjacent_splices = {}
for mask in range(64):
    if any(mask >> i & 1 and i not in MAJORITY_EDGES for i in range(6)):
        continue
    if mask.bit_count() > 2:
        continue  # All edges meet port 3, of internal degree two.
    tests = []
    for perm in permutations(PORTS):
        mapped = tuple(PAIRS.index(tuple(sorted((perm[a],perm[b]))))
                       for a,b in PAIRS)
        for links in range(1,15):
            duplicates = [0]*4
            for i,(a,b) in enumerate(PAIRS):
                if not (links >> a & 1 or links >> b & 1):
                    if mask >> i & 1 and mask >> mapped[i] & 1:
                        duplicates[a] += 1
                        duplicates[b] += 1
            if max(duplicates) >= 2:
                continue
            two = [(i,mapped[i],(links >> a & 1)+(links >> b & 1))
                   for i,(a,b) in enumerate(PAIRS)]
            four = [(*first,*(mapped[i] for i in second),links.bit_count())
                    for first in MATCHINGS for second in MATCHINGS if first != second]
            tests.append((two,four))
    adjacent_splices[mask] = tests

counts = [0,0]
locations = set()
for mode in product(range(3), repeat=6):
    num = mode.count(2)
    if num > 1:
        continue
    residue = [((1,3) if i in MAJORITY_EDGES else (0,2)) for i in range(6)]
    for i,q in enumerate(mode):
        if q < 2:
            residue[i] = (residue[i][q],)
    for mask, tests in adjacent_splices.items():
        if any(mask >> i & 1 and 1 not in residue[i] for i in range(6)):
            continue
        for two,four in tests:
            if any(any((x+y+d) % 4 == 0 for x,y in product(residue[a],residue[b]))
                   for a,b,d in two):
                continue
            if any(any((sum(z)+d) % 4 == 0 for z in product(*(residue[i] for i in (a,b,c,e))))
                   for a,b,c,e,d in four):
                continue
            break
        else:
            counts[num] += 1
            if num == 1:
                locations.add(PAIRS[mode.index(2)])
assert counts == [0,24]
assert locations == {(0,1),(0,2),(1,2)}
print("3-1 case, adjacency allowed: 0 rigid profiles and 24 with one flexible majority pair.")
