#!/usr/bin/env python3
"""Audit minimum-length exterior packs by two independent enumerations."""
from itertools import product
from random import Random


def pack_minima(n, m, edges):
    # M is diagonal on the first n left/right indices. The last m on
    # each side are the designated input and destination leaves.
    keys = range(n + m)
    adj = [[r for l0, r in edges if l0 == l] for l in keys]
    opts = []
    for l in range(n, n + m):
        def walk(l0, used, choice):
            for r in adj[l0]:
                if r == l0 and l0 < n:
                    continue  # cannot traverse the matching backward as an arc
                if r >= n:
                    yield (used, r, (*choice, (l0, r)))
                elif r not in used:
                    yield from walk(r, used | {r}, (*choice, (l0, r)))
        opts.append(tuple(walk(l, set(), ())))
    best, opt = n + 1, set()
    all_packs = {}
    for pack in product(*opts):
        used, dest, N = set(), set(), {}
        for blocks, sink, choices in pack:
            if used & blocks or sink in dest:
                break
            used.update(blocks)
            dest.add(sink)
            N.update(choices)
        else:
            a = len(used)
            N.update((i, i) for i in range(n) if i not in used)
            perm = tuple(N[i] for i in keys)
            all_packs[perm] = a
            if a <= best:
                if a < best:
                    best, opt = a, set()
                opt.add(perm)
    return (best, opt), all_packs


def matching_minima(n, m, edges):
    keys = range(n + m)
    adj = [[r for l0, r in edges if l0 == l] for l in keys]
    best, opt = n + 1, set()

    def rec(l, perm, used, a):
        nonlocal best, opt
        if a > best:
            return
        if l == n + m:
            if a < best:
                best, opt = a, set()
            opt.add(perm)
        else:
            for r in adj[l]:
                if r not in used:
                    rec(l + 1, (*perm, r), used | {r}, a + (l < n and l != r))

    rec(0, (), set(), 0)
    return best, opt


def parity(p):
    return sum(a > b for i, a in enumerate(p) for b in p[i+1:]) % 2


def destination(N, n):
    out = []
    for i in range(n, len(N)):
        j = N[i]
        seen = set()
        while j < n:
            assert j not in seen
            seen.add(j)
            j = N[j]
        out.append(j)
    return tuple(out)


def differences(A, B):
    inv = {r: l for l, r in enumerate(A)}
    perm = [inv[r] for r in B]
    seen = set()
    for i in range(len(A)):
        if i in seen or perm[i] == i:
            continue
        j, cy = i, []
        while j not in seen:
            seen.add(j)
            cy.append(j)
            j = perm[j]
        assert j == i
        yield cy


def audit(n, m, edges):
    best, opt = matching_minima(n, m, edges)
    independent, all_packs = pack_minima(n, m, edges)
    assert (best, opt) == independent
    adj = [[r for l,r in edges if l == i and r < n and r != i] for i in range(n)]
    g = n+1
    for start in range(n):
        def dfs(u, used):
            ans = n+1
            for v in adj[u]:
                if v == start:
                    ans = min(ans, len(used))
                elif v not in used:
                    ans = min(ans, dfs(v,used | {v}))
            return ans
        g = min(g,dfs(start,{start}))
    checked, short = 0, 0
    for A in sorted(opt):
        assert parity(A) == ((best + parity(destination(A,n))) % 2)
        opp = [a for N,a in all_packs.items()
               if parity(destination(A,n)) != parity(destination(N,n))]
        delta = min(opp,default=n+1)-best if opp else n+1
        res = [[] for _ in A]
        inv = {r:i for i,r in enumerate(A)}
        for l,r in edges:
            if r != A[l]:
                res[l].append((inv[r], int(l<n and r!=l)-int(l<n and A[l]!=l)))
        even_gap = g
        for start in range(len(A)):
            def residual(u, used, weight):
                nonlocal even_gap
                for v,w in res[u]:
                    new = weight+w
                    if v == start:
                        assert new >= 0
                        if (len(used)+new) % 2 == 0:
                            even_gap = min(even_gap,new)
                    elif v > start and not v in used:
                        residual(v,used | {v},new)
            residual(start,{start},0)
        assert even_gap == min(delta,g)
        if delta < g:
            short += 1
            candidates = []
            for B,a in all_packs.items():
                if a != best+delta or parity(destination(A,n)) == parity(destination(B,n)):
                    continue
                cy = list(differences(A,B))
                if len(cy) == 1:
                    assert len(cy[0]) % 2 == delta % 2
                    candidates.append(B)
            assert candidates
        for B in sorted(opt):
            C = list(A)
            for cy in differences(A, B):
                before = parity(destination(C,n))
                for i in cy:
                    C[i] = B[i]
                assert tuple(C) in opt  # independently obtained as pure optimum ears
                after = parity(destination(C,n))
                assert (before != after) == (len(cy) % 2 == 0)
                checked += 1
            assert tuple(C) == B
    return len(opt), checked, short


def sharp_example():
    M = [(0,5),(1,0),(2,2),(3,3),(6,1),(7,4),(4,6),(5,7)]
    orderL, orderR = ({v:i for i,(v,_) in enumerate(M)},
                      {v:i for i,(_,v) in enumerate(M)})
    diagonal = {(i,i) for i in range(8)}
    cycle = {(orderL[i],orderR[(i-j)%6]) for i in range(6) for j in (0,1)}
    seams = {(8,orderR[6]),(9,orderR[7]),(orderL[6],8),(orderL[7],9)}
    edges = diagonal | cycle | seams
    best, opt = matching_minima(8,2,edges)
    assert best == 6 and len(opt) == 2
    assert {destination(N,8) for N in opt} == {(8,9),(9,8)}
    A,B = sorted(opt)
    assert [len(cy) for cy in differences(A,B)] == [6]
    return audit(8,2,edges)


def main():
    opts, flips, gaps = sharp_example()
    rng = Random(641650)
    fixtures = 1
    for n in range(2,7):
        for m in range(2,5):
            stubs = [i for i in range(n) for _ in range(2)] + list(range(n,n+m))
            right = stubs[:]
            accepted = 0
            while accepted < 30:
                rng.shuffle(right)
                extra = set(zip(stubs,right))
                if len(extra) != len(stubs) or any(l==r<n for l,r in extra):
                    continue
                # Independent random omissions of endpoints leave equally sized
                # sets after truncation, not necessarily the same terminal labels.
                keep = rng.randrange(1,m+1)
                P, T = [rng.sample(range(n,n+m),keep) for _ in range(2)]
                pl = {x:n+i for i,x in enumerate(P)}
                tr = {x:n+i for i,x in enumerate(T)}
                edges = {(pl.get(l,l),tr.get(r,r)) for l,r in extra
                         if (l<n or l in pl) and (r<n or r in tr)}
                edges |= {(i,i) for i in range(n)}
                a,b,c = audit(n,keep,edges)
                opts += a
                flips += b
                gaps += c
                accepted += 1
                fixtures += 1
    print(f"{fixtures} fixtures; {opts} optimum pack/matching identifications; "
          f"{flips} zero-cost parity flips; {gaps} short-gap sign changes; sharp 12-cycle witness")


if __name__ == "__main__":
    main()
