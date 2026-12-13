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
