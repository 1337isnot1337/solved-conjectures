"""Compare the partner-list criterion against all permitted physical splittings."""

from itertools import combinations, product
from random import Random


def component(incidences, start, excluded_site=None, excluded_edge=None):
    found, todo = {start}, [start]
    while todo:
        for neighbour, edge in incidences[todo.pop()]:
            if neighbour != excluded_site and edge != excluded_edge and neighbour not in found:
                found.add(neighbour)
                todo.append(neighbour)
    return found


def adjacency(edges, n):
    result = [[] for _ in range(n)]
    for i, (a, b) in enumerate(edges):
        result[a].append((b, i))
        result[b].append((a, i))
    return result


def sound(edges, n):
    graph = adjacency(edges, n)
    return len(component(graph, 0)) == n and all(
        b in component(graph, a, excluded_edge=i) for i, (a, b) in enumerate(edges))


def split(edges, n, choices):
    moved = {}
    for v, pair in sorted(choices.items()):
        for edge in pair:
            moved[v, edge] = n
        n += 1
    return [(moved.get((a, i), a), moved.get((b, i), b))
            for i, (a, b) in enumerate(edges)], n


def criterion(edges, arms, lists):
    n = len(arms)
    if any(not row for row in lists):
        return False
    fixed = {v: (arms[v], row[0]) for v, row in enumerate(lists) if len(row) == 1}
    partial, m = split(edges, n, fixed)
    if not sound(partial, m):
        return False
    graph = adjacency(partial, m)
    for v in range(n):
        if v in fixed or len(lists[v]) > 2:
            continue
        branch = component(graph, next(w for w, e in graph[v] if e == arms[v]),
                           excluded_site=v)
        incident = {e for w, e in graph[v] if w in branch}
        if incident == {arms[v], *lists[v]}:
            return False
    return True


def check_fixture(edges, n, exhaustive):
    stars = [[e for e, ends in enumerate(edges) if v in ends] for v in range(n)]
    assert all(len(star) == 5 for star in stars) and sound(edges, n)
    random = Random(17)
    inputs = (product(*stars) if exhaustive else
              [tuple(random.choice(star) for star in stars) for _ in range(8)])
    tests = yes = 0
    for arms in inputs:
        valid = {}
        options = [[e for e in star if e != arm] for star, arm in zip(stars, arms)]
        for partners in product(*options):
            actual, order = split(edges, n, dict(enumerate(zip(arms, partners))))
            valid[partners] = sound(actual, order)
        sublists = [[s for k in range(1, 5) for s in combinations(row, k)] for row in options]
        cases = (product(*sublists) if exhaustive else
                 (tuple(random.choice(rows) for rows in sublists) for _ in range(300)))
        for rows in cases:
            exact = any(valid[mates] for mates in product(*rows))
            assert criterion(edges, arms, rows) == exact
            tests += 1
            yes += int(exact)
    return tests, yes


def forced_bridge_at_two_errors():
    from verify_fifteen_cell_colouring_parity import extend, reduce_column, star_lists
    from verify_signed_ternary_smoothing_switches import encode, physical_trails

    edges = list(combinations(range(6), 2))
    stars = star_lists(edges, 6)
    basis = {}
    for star in stars:
        bigger = extend(basis, encode(star))
        if bigger is not None:
            basis = bigger
    arms = [4, 6, 10, 13, 14, 14]
    errors = {0, 2}
    forced = 8
    residual = encode(arms) ^ encode(errors) ^ ((1 << len(edges))-1)
    assert reduce_column(residual ^ (1 << forced), basis) == 0
    choices = [[e for e in s if e != a] for s, a in zip(stars, arms)]
    count = 0
    for mates in product(*choices):
        pairs = list(zip(arms, mates))
        trails, no_circles = physical_trails(edges, pairs, stars)
        if not no_circles:
            continue
        cubic = [(a, b) for a, b, _ in trails]
        graph = adjacency(cubic, 6)
        if len(component(graph, 0)) != 6:
            continue
        feasible = any(all(((sign >> a) ^ (sign >> b)
                            ^ sum(e in errors for e in trail)) & 1
                           for a, b, trail in trails) for sign in range(32))
        if feasible:
            i, = [i for i, (_, _, trail) in enumerate(trails) if forced in trail]
            assert cubic[i][1] not in component(graph, cubic[i][0], excluded_edge=i)
            count += 1
    assert count
    return count


if __name__ == '__main__':
    small = [(0, 1)] * 5
    four = list(combinations(range(4), 2)) + [(0, 1), (1, 2), (2, 3), (0, 3)]
    branches = [(0, 1), (0, 2)] + [(1, 2)] * 4
    branches += [(0, 3), (0, 4), (0, 5), (3, 4), (3, 5), (4, 5)] + [(3, 4), (3, 5), (4, 5)]
    # The first vertex has a two-stub bank and a three-stub bank.
    stars = [[i for i, ends in enumerate(branches) if v in ends] for v in range(6)]
    arms = [star[0] for star in stars]
    arms[0] = stars[0][2]
    rows = [[e for e in star if e != a] for a, star in zip(arms, stars)]
    rows[0] = stars[0][3:]
    assert not criterion(branches, arms, rows)
    rows[0] = [stars[0][0], stars[0][-1]]
    assert criterion(branches, arms, rows)
    for n, edges, exhaustive in [(2, small, True), (4, four, False), (6, branches, False)]:
        print(n, 'sites, systems and positive outcomes:', check_fixture(edges, n, exhaustive))
    print('Signed six-site systems carrying the prescribed forced bridge:', forced_bridge_at_two_errors())
