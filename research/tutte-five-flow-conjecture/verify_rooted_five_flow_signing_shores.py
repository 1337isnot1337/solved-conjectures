"""Exact cut tests versus native odd-current lifts for signed rooted five-flows."""

from array import array
from collections import Counter, deque
from itertools import combinations


def odd_lift(n, edges, demands):
    """Find currents -3,-1,1,3 by augmenting paths, then check all divergences."""
    residual = [{} for _ in range(n + 2)]
    start, finish = n, n + 1

    def arc(u, v, cap):
        assert v not in residual[u]
        residual[u][v] = cap
        residual[v][u] = 0

    supplies = list(demands)
    for u, v in edges:
        arc(u, v, 3)
        supplies[u] += 3
        supplies[v] -= 3
    assert not sum(supplies) and all(x % 2 == 0 for x in supplies)
    for u, twice in enumerate(supplies):
        if twice > 0:
            arc(start, u, twice // 2)
        if twice < 0:
            arc(u, finish, -twice // 2)
    while any(residual[start].values()):
        parent = {start: None}
        queue = deque([start])
        while queue and finish not in parent:
            u = queue.popleft()
            for v, cap in residual[u].items():
                if cap and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if finish not in parent:
            return None
        path = []
        v = finish
        while v != start:
            u = parent[v]
            path.append((u, v))
            v = u
        delta = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= delta
            residual[v][u] += delta
    values = [3 - 2 * residual[u][v] for u, v in edges]
    observed = [0] * n
    for (u, v), x in zip(edges, values):
        assert x in (-3, -1, 1, 3)
        observed[u] += x
        observed[v] -= x
    assert observed == demands
    return values


def rooted_lift(n, edges, neighbors, chi, s, marked):
    u, v = edges[marked]
    retained = [edge for i, edge in enumerate(edges) if s not in edge and i != marked]
    demand = [5 * x + ((neighbors[s] >> i) & 1) for i, x in enumerate(chi)] + [2]
    demand[s] = 0
    if s in (u, v):
        other = u if v == s else v
        retained.append((n, other))
        demand[other] -= 1    # Its old direct source arm is gone.
        demand[n] += 1        # The new subdivision receives that source arm.
    else:
        retained.extend(((u, n), (n, v)))
    values = odd_lift(n + 1, retained, demand)
    if values is not None and s in (u, v):
        assert values[-1] == 3
    return values is not None


def connected(mask, neighbors):
    reached = mask & -mask
    pending = reached
    while pending:
        bit = pending & -pending
        pending ^= bit
        more = neighbors[bit.bit_length() - 1] & mask & ~reached
        reached |= more
        pending |= more
    return mask == reached


def check_graph(n, edges, signings):
    full = (1 << n) - 1
    neighbors = [0] * n
    for a, b in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
    assert all(row.bit_count() == 3 for row in neighbors)
    widths = array('b', [0]) * (full + 1)
    for mask in range(1, full + 1):
        bit = mask & -mask
        rest = mask ^ bit
        widths[mask] = widths[rest] + 3 - 2 * (neighbors[bit.bit_length() - 1] & rest).bit_count()

    stats, descriptions, all_successes = Counter(), {}, set()
    for plus in signings:
        chi = [1 if (plus >> i) & 1 else -1 for i in range(n)]
        ordinary = odd_lift(n, edges, [5 * x for x in chi]) is not None
        # g<=0 requires p<=2. Retain those rows after checking feasibility
        # on every proper nonempty shore (one failed shore suffices to reject).
        small = []
        min_p = 100
        for y in range(1, full):
            signed_order = 2 * (y & plus).bit_count() - y.bit_count()
            p = (3 * widths[y] - 5 * signed_order) // 2
            min_p = min(min_p, p)
            if p <= 2:
                small.append((y, p))
            if p < 0:
                break
        assert ordinary == (min_p >= 0)
        if not ordinary:
            continue
        strict = min_p > 0
        stats['strict' if strict else 'nonstrict'] += 1
        for s in range(n):
            if chi[s] < 0:
                continue
            bit = 1 << s
            scores = [(p + (neighbors[s] & y).bit_count() - 2, y)
                      for y, p in small if y & bit]
            assert (0, bit) in scores
            lowest = min(g for g, _ in scores)
            ties = {y for g, y in scores if g == lowest}
            maximal, minimal = 0, full
            for y in ties:
                maximal |= y
                minimal &= y
            assert maximal in ties and minimal in ties
            if lowest < 0:
                assert not strict and lowest == -1
                assert all((neighbors[s] & y).bit_count() == 1 for y in ties)
                stats['all_blocked_sources'] += 1
            else:
                assert lowest == 0 and maximal != full and minimal == bit
                if strict and maximal != bit:
                    assert (neighbors[s] & maximal).bit_count() == 1
                    assert connected(maximal, neighbors) and connected(full ^ maximal, neighbors)
            descriptions[plus, s] = (lowest, maximal, widths[maximal], len(ties))
            for i, (a, b) in enumerate(edges):
                ends = ((1 << a) | (1 << b)) & ~bit
                by_shores = all(g >= bool(y & ends) for g, y in scores)
                by_one_shore = lowest == 0 and not (maximal & ends)
                native = rooted_lift(n, edges, neighbors, chi, s, i)
                assert native == by_shores == by_one_shore
                stats['accepted' if native else 'rejected'] += 1
                if native:
                    all_successes.add((s, i))
                if s in (a, b):
                    stats['accepted_incident' if native else 'rejected_incident'] += 1
    return stats, descriptions, all_successes


def main():
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(i + 5, (i + 2) % 5 + 5) for i in range(5)] + [(i, i + 5) for i in range(5)])
    bisections = (sum(1 << i for i in half) for half in combinations(range(10), 5))
    stats, _, successes = check_graph(10, petersen, bisections)
    assert len(successes) == 150
    assert stats['strict'] == 0 and stats['nonstrict'] == stats['all_blocked_sources'] == 60
    assert (stats['accepted'], stats['rejected']) == (1200, 3300)
    print('All Petersen bisections:', dict(stats))

    # J5 consists of five claws. Its first leaves form a pentagon; the
    # other two rails are joined crosswise at the wrap to form a ten-cycle.
    flower = ([(i, j + i) for i in range(5) for j in (5, 10, 15)] +
              [(5 + i, 5 + (i + 1) % 5) for i in range(5)] +
              [(10 + i, 11 + i if i < 4 else 15) for i in range(5)] +
              [(15 + i, 16 + i if i < 4 else 10) for i in range(5)])
    plus = 218457
    stats, descriptions, _ = check_graph(20, flower, [plus])
    assert stats['strict'] == 1 and stats['accepted'] and stats['rejected']
    for s, size in ((4, 7), (8, 13)):
        lowest, bank, width, tie_count = descriptions[plus, s]
        assert lowest == 0 and bank.bit_count() == size and tie_count > 1
        print(f'J5 source {s}: maximal shore size {size}, width {width}, {tie_count} minimizers.')
    print('One strict flower signing:', dict(stats))

    # An ordinarily infeasible signing can still admit a rooted lift.
    # In Q3 the positive closed star has width six and sign sum four.
    cube = [(a, a ^ k) for a in range(8) for k in (1, 2, 4) if a < a ^ k]
    neighbors = [sum(1 << (a ^ k) for k in (1, 2, 4)) for a in range(8)]
    chi = [1 if a in (0, 1, 2, 4) else -1 for a in range(8)]
    assert odd_lift(8, cube, [5 * x for x in chi]) is None
    assert {edge for i, edge in enumerate(cube) if rooted_lift(8, cube, neighbors, chi, 0, i)} == {
        (3, 7), (5, 7), (6, 7)}
    print('Cube closed-star signing: three rooted marks survive ordinary infeasibility.')


if __name__ == '__main__':
    main()
