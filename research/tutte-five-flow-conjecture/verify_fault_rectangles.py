"""Enumerate physical socket assignments and check their bisection rectangles."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def enumerate_sectors(n, edges, high=None, low=None, high_values=(3, 3), low_values=(2, 2)):
    ordinary = [i for i in range(len(edges)) if i not in (high, low)]
    neighbors = [[] for _ in range(n)]
    for i in ordinary:
        u, v = edges[i]
        neighbors[u].append((v, i))
        neighbors[v].append((u, i))
    parent, order = {}, []
    for root in range(n):
        if root in parent:
            continue
        parent[root] = None
        branch = [root]
        for u in branch:
            for v, i in neighbors[u]:
                if v not in parent:
                    parent[v] = (u, i)
                    branch.append(v)
        order.extend(branch)
    tree = {item[1] for item in parent.values() if item is not None}
    chords = [i for i in ordinary if i not in tree]
    fixed = [0]*n
    if high is not None:
        for edge, values in ((high, high_values), (low, low_values)):
            for v, x in zip(edges[edge], values, strict=True):
                fixed[v] += x
    for values in product(range(1, 5), repeat=len(chords)):
        totals = fixed.copy()
        currents = [0]*len(edges)
        for i, x in zip(chords, values, strict=True):
            u, v = edges[i]
            totals[u] += x
            totals[v] += 5-x
            currents[i] = x
        for v in reversed(order):
            if parent[v] is None:
                if totals[v] % 5:
                    break
                continue
            x = -totals[v] % 5
            if not x:
                break
            i = parent[v][1]
            currents[i] = x if edges[i][0] == v else 5-x
            totals[v] += x
            totals[parent[v][0]] += 5-x
        else:
            assert all(t in (5, 10) for t in totals)
            yield sum(1 << v for v, t in enumerate(totals) if t == 10), currents


def audit(name, n, edges):
    masks = [(1 << u) | (1 << v) for u, v in edges]
    full = (1 << n)-1
    cuts = [[i for i, mask in enumerate(masks) if (mask & s).bit_count() == 1]
            for s in range(full+1)]
    stars = [{i for i, mask in enumerate(masks) if mask & (1 << v)} for v in range(n)]
    ordinary, local_ordinary = set(), Counter()
    for b, row in enumerate_sectors(n, edges):
        ordinary.add(b)
        def socket(v, i):
            return row[i] if edges[i][0] == v else 5-row[i]
        for k, (u, v) in enumerate(edges):
            if socket(v, k) == 4:
                u, v = v, u
            if socket(u, k) != 4:
                continue
            for i, j in product(stars[u]-{k}, stars[v]-{k}):
                if socket(u, i) == 2 and socket(v, j) == 3 and not masks[i] & masks[j]:
                    local_ordinary[b, i, j, k] += 1
    tables = defaultdict(Counter)
    for i, j in permutations(range(len(edges)), 2):
        if masks[i] & masks[j]:
            continue
        for b, _ in enumerate_sectors(n, edges, high=i, low=j):
            tables[b][i, j] += 1
    exact = 0
    for b in set(tables) | ordinary:
        for k, (u, v) in enumerate(edges):
            if b & (1 << v):
                u, v = v, u
            if not b & (1 << u) or b & (1 << v):
                continue
            moved = b ^ masks[k]
            for i, j in product(stars[u]-{k}, stars[v]-{k}):
                (ii,) = stars[u]-{i, k}
                (jj,) = stars[v]-{j, k}
                if masks[i] & masks[j] or masks[ii] & masks[jj]:
                    continue
                diff = tables.get(b, Counter())[i, j] - tables.get(moved, Counter())[jj, ii]
                assert diff == local_ordinary[b, i, j, k] - local_ordinary[moved, jj, ii, k]
                exact += 1
    proper = active = switches = strict_gains = cycle_checks = 0
    simultaneous = {}
    for b, counts in tables.items():
        d = [(5*(2*(b&s).bit_count()-s.bit_count())-3*len(cuts[s]))//2
             for s in range(full+1)]
        assert max(d) <= 1 and (max(d) == 0) == (b in ordinary)
        if max(d) == 0:
            continue
        high = {i for i, _ in counts}
        low = {j for _, j in counts}
        h = sum(1 << v for v in range(n) if stars[v] & high)
        l = sum(1 << v for v in range(n) if stars[v] & low)
        assert not h & l
        i0, j0 = next(iter(counts))
        for i, j in product(high, low):
            assert counts[i, j] > 0
            assert counts[i, j]*counts[i0, j0] == counts[i, j0]*counts[i0, j]
        proper += 1
        active += len(high) > 1 and len(low) > 1
        violations = [s for s in range(full+1) if d[s] > 0]
        assert all(s & h == h and s & l == 0 for s in violations)
        simultaneous[b] = (h, l, violations)
        adjacency = defaultdict(set)
        for i in set().union(*(cuts[s] for s in violations)):
            u, v = edges[i]
            adjacency[u].add(v)
            adjacency[v].add(u)
        assert all(len(xs) <= 2 for xs in adjacency.values())
        unseen, cycle_mask, cycles = set(adjacency), 0, 0
        while unseen:
            group = [unseen.pop()]
            for v in group:
                for w in adjacency[v] & unseen:
                    group.append(w)
                    unseen.remove(w)
            if all(len(adjacency[v]) == 2 for v in group):
                cycle_mask |= sum(1 << v for v in group)
                cycles += 1
        if cycles:
            changed = tables[b ^ cycle_mask]
            assert all(changed[t] >= 2**cycles*x for t, x in counts.items())
            cycle_checks += 1
        centers = set()
        for k, (u, v) in enumerate(edges):
            if h & (1 << u):
                u, v = v, u
            if not (l & (1 << u) and h & (1 << v)):
                continue
            assert u not in centers and v not in centers
            centers.update((u, v))
            moved = b ^ masks[k]
            for i, j in product(high & stars[v], low & stars[u]):
                (other_v,) = stars[v]-{i, k}
                (other_u,) = stars[u]-{j, k}
                gain = tables[moved][other_u, other_v] - counts[i, j]
                assert gain >= 0 and (gain == 0 or moved in ordinary)
                strict_gains += gain > 0
                switches += 1
    corners = 0
    for (b, (h, l, ss)), (other, (hh, ll, rr)) in combinations(simultaneous.items(), 2):
        if not h & ll or not l & hh:
            continue
        for s, r in product(ss, rr):
            p, q = s & ~r, r & ~s
            crosses = sum(bool(mask & p) and bool(mask & q) for mask in masks)
            ds = (b&s).bit_count() - (other&s).bit_count()
            dr = (other&r).bit_count() - (b&r).bit_count()
            assert 3*crosses+2 <= 5*min(ds, dr)
            corners += 1
    print(f"{name}: {proper} nonzero rectangles, {active} with both sides nontrivial, "
          f"{switches} adjacent switches ({strict_gains} strict gains), "
          f"{corners} opposite-corner checks, {exact} flow-count identities, "
          f"{cycle_checks} cycle flips.")
    return active, strict_gains, corners, cycle_checks


if __name__ == '__main__':
    cube = [(u, u ^ j) for j in (1, 2, 4) for u in range(8) if u < u ^ j]
    cap = [edge for edge in combinations(range(4), 2) if edge != (0, 1)]
    cap += [(0, 4), (1, 4)]
    barbell = cap + [(u+5, v+5) for u, v in cap] + [(4, 9)]
    prism = ([(i, (i+1)%5) for i in range(5)] +
             [(5+i, 5+(i+1)%5) for i in range(5)] + [(i, i+5) for i in range(5)])
    square_cut = [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (6, 7),
                  (0, 4), (0, 7), (3, 4), (3, 7), (1, 5), (2, 6)]
    outcomes = [audit("cube", 8, cube), audit("two subdivided tetrahedra", 10, barbell),
                audit("pentagonal prism", 10, prism), audit("two paths with a square cut", 8, square_cut)]
    assert all(sum(column) for column in zip(*outcomes, strict=True))
