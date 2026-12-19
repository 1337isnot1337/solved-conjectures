"""Ranks for the tetrahedral defect code and its local consistency tests."""
from itertools import combinations
from functools import lru_cache
from random import Random


def extend(W, v):
    return W | frozenset(x ^ v for x in W)


def spaces(m, d):
    lower = {frozenset((0,))}
    for _ in range(d):
        lower = {extend(W, v) for W in lower for v in range(1, 1 << m)
                 if v not in W}
    return sorted(lower, key=lambda W: tuple(sorted(W)))


def echelon(rows):
    result = {}
    for v in rows:
        while v:
            p = v.bit_length()-1
            if p not in result:
                result[p] = v
                break
            v ^= result[p]
    return result


def coordinate(W):
    c = {0: 0}
    i = 0
    for v in sorted(W):
        if v not in c:
            c.update({v ^ x: (1 << i) | y for x, y in list(c.items())})
            i += 1
    return c


def check(m):
    planes, solids = spaces(m, 2), spaces(m, 3)
    p = {D: i for i,D in enumerate(planes)}
    w = {W: (3*i, coordinate(W)) for i,W in enumerate(solids)}

    @lru_cache(None)
    def triple(x,y,z):
        return 1 << p[frozenset((0,x^y,x^z,y^z))]

    @lru_cache(None)
    def tetra(x,y,z,u):
        W = frozenset((0,x^y,x^z,x^u,y^z,y^u,z^u,x^y^z^u))
        if len(W) == 4:
            return 0, 0
        idx, coords = w[W]
        return coords[x^y^z^u] << idx, sumxor(
            triple(*Y) for Y in combinations((x,y,z,u),3))

    local_images = [None]*(3*len(solids))
    for i,W in enumerate(solids):
        for v, bits in w[W][1].items():
            if bits and bits & (bits-1) == 0:
                image = sumxor(1 << p[D] for D in planes if D <= W and v not in D)
                local_images[3*i+bits.bit_length()-1] = image
    assert all(x is not None for x in local_images)

    def expand(v):
        out = 0
        while v:
            b = v & -v
            out ^= local_images[b.bit_length()-1]
            v ^= b
        return out

    for X in combinations(range(1 << m),4):
        row, direct = tetra(*X)
        assert expand(row) == direct

    def constraints():
        for U in spaces(m,4):
            for X in combinations(sorted(U-{0}),4):
                yield sumxor(tetra(*Y)[0] for Y in combinations((0,)+X,4))

    constraints = echelon(constraints())
    n = 3*len(solids)
    assert all(expand(row) == 0 for row in constraints.values())
    rank = len(echelon(local_images))
    kernel = len(planes)-rank
    assert kernel == (1 << m)-1-m
    assert n-len(constraints) == rank

    # Make one valid and one independently generated syndrome tuple.
    # The rows must accept the first and (m>=4) reject the second.
    rng = Random(564)
    f = rng.getrandbits(len(planes))
    valid = sum(((row & f).bit_count() % 2) << i
                for i,row in enumerate(local_images))
    assert all((r & valid).bit_count() % 2 == 0 for r in constraints.values())
    if m >= 4:
        arbitrary = rng.getrandbits(n)
        assert any((r & arbitrary).bit_count() % 2 for r in constraints.values())
    if m >= 3:
        single_plane = [sum((1 << j) for j,row in enumerate(local_images)
                            if (row >> i) & 1) for i in range(len(planes))]
        assert all(sum(bool((v >> j) & 7) for j in range(0,n,3)) ==
                   (1 << (m-2))-1 for v in single_plane)
    if m == 4:
        admits = lambda v: all((r & v).bit_count() % 2 == 0
                              for r in constraints.values())
        assert not any(admits(a << (3*i))
                       for i in range(len(solids)) for a in range(1,8))
        assert not any(admits((a << (3*i)) | (b << (3*j)))
                       for i,j in combinations(range(len(solids)),2)
                       for a in range(1,8) for b in range(1,8))
    print(m, "planes", len(planes), "input kernel",kernel,"syndrome bits",n,
          "defect rank",rank,"local constraint rank",len(constraints))


def sumxor(xs):
    a = 0
    for x in xs:
        a ^= x
    return a


if __name__ == '__main__':
    for m in (3,4,5):
        check(m)
