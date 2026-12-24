#!/usr/bin/env python3
"""Check two obstructions, sampled contacts and the marked Walecki construction."""
from itertools import combinations
from random import Random



def edges(path):
    return {tuple(sorted(uv)) for uv in zip(path, path[1:])}


def covers(paths, host):
    assert all(len(p) >= 2 and len(p) == len(set(p)) for p in paths)
    parts = [edges(p) for p in paths]
    assert sum(map(len, parts)) == len(set().union(*parts))
    assert set().union(*parts) == host, (paths, set().union(*parts) - host, host - set().union(*parts))


def walecki(m):
    out = []
    for i in range(m):
        finite = [i]
        for j in range(1, m):
            finite += [(i-j) % (2*m), (i+j) % (2*m)]
        finite.append((i-m) % (2*m))
        out.append([-1, *finite, -1])
    return out


def path_and_chord(cycle, edge):
    vertices = cycle[:-1]
    for j in range(len(vertices)):
        if {vertices[j], cycle[j+1]} == set(edge):
            return vertices[j+1:] + vertices[:j+1]
    raise AssertionError(edge)


def dense():
    marked_checks = 0
    for m in range(1, 25):
        cycles = walecki(m)
        complete = set(combinations(range(-1, 2*m), 2))
        assert sum(len(edges(c)) for c in cycles) == len(complete)
        together = set().union(*(edges(c) for c in cycles))
        assert together == complete
        color = {e: i for i,c in enumerate(cycles) for e in edges(c)}
        anti = {color[(a,a+m)]: (a,a+m) for a in range(m)}
        for L in range(1,m+1):
            d = m+1 if m % 2 == 0 else m-1
            selections = [[-1, *range(L)]]
            if m-L >= 2:
                selections.append([j*d % (2*m) for j in range(L+1)])
            for bonus in selections:
                chosen = {color[e]: e for e in edges(bonus)}
                assert len(chosen) == L
                omitted = {i: anti[i] for i in range(m) if i not in chosen}
                host = complete - set(omitted.values())
                parts = [path_and_chord(c, (chosen | omitted)[i])
                         for i,c in enumerate(cycles)]
                u = bonus[0]
                missing_partners = {v: w for xy in omitted.values()
                                    for v,w in (xy,xy[::-1])}
                if u == -1:
                    expected_types = {False} | ({True} if omitted else set())
                else:
                    assert u in missing_partners
                    expected_types = {True}
                usable = [v for v in range(-1,2*m)
                          if v not in bonus and v != missing_partners.get(u)]
                assert expected_types <= {v in missing_partners for v in usable}
                for kind in expected_types:
                    v = next(v for v in usable if (v in missing_partners) == kind)
                    new = 2*m
                    covers(parts + [bonus[::-1] + [new, v]],
                           host | {tuple(sorted((u,new))),tuple(sorted((v,new)))})
                    marked_checks += 1

            if L < m:
                bonus = list(range(L+1))
                chosen = {color[e]: e for e in edges(bonus)}
                for root_is_missing in (False, True):
                    omitted = {i: (-1, (0 if root_is_missing else m) if i == 0 else i+m)
                               for i in range(m) if i not in chosen}
                    host = complete - set(omitted.values())
                    leaves = {e[1] for e in omitted.values()}
                    parts = [path_and_chord(c,(chosen|omitted)[i])
                             for i,c in enumerate(cycles)]
                    assert (0 in leaves) == root_is_missing
                    targets = [v for v in range(2*m) if v not in bonus and v not in leaves]
                    assert targets
                    if not root_is_missing:
                        targets.append(-1)
                    others = leaves - set(bonus)
                    if len(leaves) > int(root_is_missing):
                        assert others
                        targets.append(next(iter(others)))
                    for v in targets:
                        new = 2*m
                        covers(parts + [bonus[::-1] + [new,v]],
                               host | {(0,new),tuple(sorted((v,new)))})
                        marked_checks += 1
    return marked_checks


def two_cover(host):
    adj = {}
    for i,(u,v) in enumerate(sorted(host)):
        adj.setdefault(u,[]).append((v,i))
        adj.setdefault(v,[]).append((u,i))
    full = (1 << len(host)) - 1
    found = set()

    def dfs(v, seen, mask):
        if mask:
            if full ^ mask in found:
                return True
            found.add(mask)
        return any(dfs(w, seen | {w}, mask | (1 << i))
                   for w,i in adj[v] if w not in seen)

    return any(dfs(v, {v}, 0) for v in adj)


def check_absorption_obstructions():
    for m, cycle, path in [
        (5, [0, 1, 2, 4, 3, 5, -5, -3, -4, -2, -1, 0],
         [5, 4, 1, 3, 2, -2, -3, -1, -4, -5]),
        (6, [0, 1, 2, 3, 4, 5, 6, -6, -5, -4, -3, -2, -1, 0],
         [6, 4, 2, 5, 3, 1, -1, -3, -5, -2, -4, -6]),
    ]:
        vertices = set(range(-m, m + 1))
        assert cycle[0] == cycle[-1] == 0 and len(cycle) == 2*m + 2
        assert set(cycle) == vertices and (cycle[1], cycle[-2]) == (1, -1)
        assert len(path) == 2*m and set(path) == vertices - {0}
        assert (path[0], path[-1]) == (m, -m)
        assert ((-1, 1) in edges(path)) == (m == 6)
        host = edges(cycle) | edges(path)
        assert len(host) == 4*m
        assert not two_cover(host)
        covers([cycle[:-1], cycle[-2:], path], host)


def contacts():
    rng = Random(5838)
    counts = [0]*6
    while sum(counts) < 1500:
        k = rng.randrange(6)
        r = [0, *range(3, 4+k), 1]
        common = rng.sample(r[1:-1], k)
        left, right = common[:], []
        for w in common[:]:
            if rng.randrange(2):
                left.remove(w)
                right.append(w)
        q = [10,*left,11,0,1,12,*right,13]
        if edges(r) & edges(q):
            continue
        f = edges(r) | edges(q) | {(0,2),(1,2)}
        assert two_cover(f), (r,q)
        counts[k] += 1
    return counts


if __name__ == "__main__":
    check_absorption_obstructions()
    print("11- and 13-vertex path-cycle obstructions need three paths")
    print(f"{dense()} dense marked constructions passed")
    print(f"1500 sampled path-cycle contacts checked by number of extra contacts: {contacts()}")
