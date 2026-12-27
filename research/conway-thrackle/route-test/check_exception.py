"""Check one signed pattern for two hexagons, including all restrictions.

A positive crossing entry j in row i means that the cyclic list of
outgoing rays at the crossing starts (i,j,-i,-j). With a negative
entry it starts (i,-j,-i,j). Positive rays point forward.
"""
from collections import Counter
from itertools import combinations

words = (
    ( +5,  +9, +11, -10,  -8,  -3,  -4),
    ( +4,  -6, -12,  +7,  +5,  +9, +11, -10,  -8),
    ( +1,  +8, +10, -11,  -5,  -6, -12,  -9,  +7),
    ( -7,  +9, +12,  +6, +11, -10,  -8,  -2,  +1),
    ( +8, +10, -11,  +3,  -9,  -1,  -2,  -7, +12),
    ( +2,  +8, +10, -11,  -4,  +3,  -9),
    ( -3,  +4,  -2,  +5, +11,  +9, -10),
    ( +2,  +1,  -3,  -5,  +4,  -6, +10, -11, -12),
    ( -4,  +3, +12,  +6,  +5,  -1,  -2, +11,  -7),
    (+12,  +7,  +2,  +1,  -3,  -5,  +4,  -6,  -8),
    ( +8,  +6,  -4,  +5,  +3,  -1,  -2,  -9,  -7),
    (-10,  -5,  +2,  +8,  -4,  +3,  -9),
)
root = (1, 7, -12, -6)

edges = set(range(1,13))
bad = {9,10,11,12}
vertices = [root] + [(-e,e+1) for e in range(1,12) if e != 6]


def require(ok):
    if not ok:
        raise ValueError("inconsistent pattern or unexpected face count")


def check_data():
    require(len(words)==len(edges))
    require(Counter(d for v in vertices for d in v) == Counter(edges | {-e for e in edges}))
    for i,row in enumerate(words,1):
        adjacent = {abs(d) for v in vertices if i in v or -i in v for d in v}
        require(Counter(map(abs,row)) == Counter(edges-adjacent))
        for d in row:
            require((-i if d>0 else i) in words[abs(d)-1])


def euler(use):
    """Count vertices, crossings and face orbits in a nonempty restriction."""
    rotations = {}
    for v,row in enumerate(vertices):
        remaining = tuple(d for d in row if abs(d) in use)
        if remaining:
            rotations[v] = remaining
    nv = len(rotations)
    for i in use:
        for d in words[i-1]:
            j = abs(d)
            if i < j and j in use:
                rotations[i,j] = (i,d,-i,-d)
    nc = len(rotations)-nv
    turn = {}
    for v,row in rotations.items():
        for first,next_ in zip(row,row[1:]+row[:1]):
            turn[v,first] = (v,next_)
    swap = {}
    for i in use:
        (a,) = [v for v,row in enumerate(vertices) if i in row]
        (b,) = [v for v,row in enumerate(vertices) if -i in row]
        order = [a] + [tuple(sorted((i,abs(d)))) for d in words[i-1]
                       if abs(d) in use] + [b]
        for x,y in zip(order,order[1:]):
            swap[x,i] = (y,-i)
            swap[y,-i] = (x,i)
    require(set(swap) == set(turn) and len(swap)==2*(len(use)+2*nc))
    unseen = set(swap)
    lengths = []
    while unseen:
        d = start = next(iter(unseen))
        size = 0
        while d in unseen:
            unseen.remove(d)
            d = turn[swap[d]]
            size += 1
        require(d == start)
        lengths.append(size)
    f = len(lengths)
    # Every two retained edges meet, so this map is connected.
    twice_g = 2-(nv+nc)+(len(use)+2*nc)-f
    require(twice_g >= 0 and twice_g % 2 == 0)
    return nv,nc,f,twice_g//2,dict(sorted(Counter(lengths).items()))


def main():
    check_data()
    for use in (edges,bad,*(edges-{e} for e in sorted(bad))):
        print("keep",sorted(use),"v c f g lengths",*euler(use))
    totals = Counter()
    for n in range(1,13):
        for seq in combinations(sorted(edges),n):
            use = set(seq)
            genus = euler(use)[3]
            require(genus == int(bad<=use))
            totals[genus] += 1
    require(totals == {0:3839,1:256})
    print("nonempty restrictions by genus",dict(totals))


if __name__ == "__main__":
    main()
