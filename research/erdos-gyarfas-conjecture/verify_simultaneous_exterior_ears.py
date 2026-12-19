#!/usr/bin/env python3
"""Direct finite audit of disjoint-ear / one-sided Hall shore certificates."""
from itertools import product
from random import Random


def validate(n, m, arcs):
    # Left 0..n-1 and right 0..n-1 denote matched exterior blocks;
    # left n..n+m-1 and right n..n+m-1 are separate terminal sets.
    adj = [[] for _ in range(n+m)]
    incoming = [0]*(n+m)
    assert len(arcs) == len(set(arcs))
    for l, r in arcs:
        assert l != r or l >= n  # no second copy of an exterior matching edge
        adj[l].append(r)
        incoming[r] += 1
    assert [len(a) for a in adj] == incoming == [2]*n+[1]*m
    all_shores = []
    for lmask in range(1 << n):
        need = set()
        for l in range(n):
            if lmask >> l & 1:
                need.update([l, *adj[l]])
        qmask = sum(1 << (r-n) for r in need if r >= n)
        rneed = sum(1 << r for r in need if r < n)
        for rmask in range(1 << n):
            if rmask & rneed != rneed:
                continue
            b = rmask.bit_count() - lmask.bit_count()
            p = sum(1 << i for i in range(m)
                    if adj[n+i][0] < n and rmask >> adj[n+i][0] & 1)
            boundary = sum((rmask >> i & 1) != (lmask >> i & 1)
                           for i in range(n))
            boundary += sum((l < n and (lmask >> l & 1))
                            != (r < n and (rmask >> r & 1))
                            for l, r in arcs)
            qexits = sum(1 for l,r in arcs if l < n and lmask >> l & 1 and r >= n)
            assert boundary == 3*b+2*qexits
            all_shores.append((p,b,qmask))

    def all_ears(l, used):
        for r in adj[l]:
            if r >= n:
                yield used | (1 << r)
            elif not used >> r & 1:
                yield from all_ears(r, used | (1 << r))

    paths = [tuple(set(all_ears(n+i, 0))) for i in range(m)]

    def pack(ids, used, omitted):
        if not ids:
            return 0
        first, *rest = ids
        return max([pack(rest, used, omitted)] + [
            1+pack(rest, used | p, omitted) for p in paths[first]
            if not (used | omitted) & p])

    faults = set()
    for mask in range(1 << m):
        ids = [i for i in range(m) if mask >> i & 1]
        for omit in range(1 << m):
            optimum = pack(ids, 0, omit << n)
            dead = sum(adj[n+i][0] >= n and omit >> (adj[n+i][0]-n) & 1
                       for i in ids)
            assert optimum == len(ids) - dead - max(
                (p & mask).bit_count()-b for p,b,q in all_shores if not q & ~omit)
            if omit == 0 and len(ids) == 2 and optimum == 1:
                faults.add(tuple(ids))
                assert any(p & mask == mask and b == 1 and q == 0
                           for p,b,q in all_shores)
    assert len({i for pair in faults for i in pair}) == 2*len(faults)

    nbr = [[] for _ in range(2*(n+m))]
    off = n+m
    for l, r in arcs:
        nbr[l].append(r+off)
        nbr[r+off].append(l)
    used_edges, chains, constraint = set(), [], set()
    for start in [i for i in range(len(nbr)) if len(nbr[i]) == 1] + list(range(len(nbr))):
        chain, u = [], start
        while True:
            nxt = next((v for v in nbr[u]
                        if tuple(sorted((u,v))) not in used_edges), None)
            if nxt is None:
                break
            a, b = (u, nxt-off) if u < off else (nxt, u-off)
            chain.append((a,b))
            used_edges.add(tuple(sorted((u,nxt))))
            u = nxt
        if not chain:
            continue
        if u == start:
            assert len(chain) % 2 == 0
        elif len(chain) % 2 == 0 and start < off:
            constraint.add(tuple(sorted((start-n,u-n))))
        chains.append(chain)
    assert faults <= constraint
    assert len(used_edges) == len(arcs)
    observed = set()
    for phases in product(range(2), repeat=len(chains)):
        red = {}
        blue = {}
        for phase, chain in zip(phases, chains):
            for i, (l,r) in enumerate(chain):
                pick = red if ((i+phase) % 2 == 0) else blue
                assert l not in pick
                pick[l] = r
        assert set(red) | set(blue) == set(range(n+m))
        for color in (red, blue):
            assert len(set(color.values())) == len(color)
            source_port_mask = sum(1 << (i-n) for i in color if i >= n)
            observed.add(source_port_mask)
            used = 0
            for start in color:
                if start < n:
                    continue
                l = start
                while True:
                    r = color[l]
                    assert not used >> r & 1
                    used |= 1 << r
                    if r >= n:
                        break
                    l = r
    for mask in range(1 << m):
        possible = any(red & mask == mask for red in observed)
        compatible = all(not(mask >> i & 1 and mask >> j & 1)
                         for i,j in constraint)
        assert possible == compatible
    return 1 << (2*m), faults


def main():
    fixtures = [
        (0,2,[(0,1),(1,0)], set()),
        (1,2,[(1,0),(2,0),(0,1),(0,2)], {(0,1)}),
        (3,3,[(0,1),(0,3),(1,2),(1,4),(2,0),(2,5),(3,0),(4,1),(5,2)], set()),
        (4,2,[(0,1),(0,3),(1,2),(1,3),(2,0),(2,1),(3,4),(3,5),
              (4,0),(5,2)], {(0,1)}),
    ]
    checked = 0
    for n,m,arcs,faults in fixtures:
        count, actual = validate(n,m,arcs)
        assert actual == faults
        checked += count
    rng = Random(640316)
    trials = 0
    for n in range(2,6):
        for m in range(2,5):
            left = [i for i in range(n) for _ in range(2)] + list(range(n,n+m))
            right = left[:]
            accepted = 0
            while accepted < 30:
                rng.shuffle(right)
                arcs = list(zip(left,right))
                if len(arcs) != len(set(arcs)) or any(l==r<n for l,r in arcs):
                    continue
                ntests, _ = validate(n,m,arcs)
                checked += ntests
                trials += 1
                accepted += 1
    print(f"verified {checked} source–destination subset pairs in {trials+len(fixtures)} fixtures "
          "(Hall shore equality, pair obstruction and complementary colors)")


if __name__ == "__main__":
    main()
