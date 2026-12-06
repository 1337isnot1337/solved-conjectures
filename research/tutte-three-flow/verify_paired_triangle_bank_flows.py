"""Construct genuine flows across negative cycles of diamonds and longer path squares."""

from itertools import combinations, product
from random import Random


def path_square_flow(demand):
    """Read vertices in order, remembering incoming contributions at the next two."""
    n = len(demand)
    states = {(0, 0): []}
    for i, target in enumerate(demand):
        following = list(range(i + 1, min(i + 3, n)))
        updated = {}
        for (first, second), partial in states.items():
            for signs in product((1, -1), repeat=len(following)):
                if (first + sum(signs) - target) % 3:
                    continue
                s = signs + (0,) * (2 - len(signs))
                key = ((second - s[0]) % 3, -s[1] % 3)
                updated[key] = partial + [(i, j, x) for j, x in zip(following, signs)]
        states = updated
    return states.get((0, 0))


def ports(n, rng):
    degree = [min(2, v) + min(2, n - v - 1) for v in range(n)]
    sockets = [5 - d for d in degree]
    active = (1, 2) if n == 4 else (0, n - 1)
    for v in active:
        sockets[v] -= 2
    silent = []
    for c in range(3):
        while any(sockets[v] for v in range(c, n, 3)):
            owners = [v for v in range(c, n, 3) if sockets[v]]
            rng.shuffle(owners)
            owners.sort(key=sockets.__getitem__, reverse=True)
            a, b = owners[:2]
            silent.append((a, b))
            sockets[a] -= 1
            sockets[b] -= 1
    rng.shuffle(silent)
    return active, silent


def silent_links(r, degree):
    # Use shifts disjoint from the active cycle.
    pairs = {(i, (i + step) % r) for i in range(r) for step in range(2, 2 + degree // 2)}
    if degree % 2:
        pairs.update((i, i + r // 2) for i in range(r // 2))
    return pairs


def graph(n, r, rng):
    choices = [ports(n, rng) for _ in range(r)]
    pairs = []
    for i in range(r):
        j = (i + 1) % r
        u = choices[i][0]
        v = choices[j][0]
        if j == 0:
            v = v[::-1]
        pairs.append((i, u, j, v))
    for i, j in sorted(silent_links(r, n // 2 + 1)):
        u = choices[i][1].pop()
        v = choices[j][1].pop()
        if rng.randrange(2):
            v = v[::-1]
        pairs.append((i, u, j, v))
    assert all(not spare for _, spare in choices)
    degrees = [0] * (r * n)
    edges = set()
    for i in range(r):
        for a in range(n):
            for b in range(a + 1, min(a + 3, n)):
                edges.add(tuple(sorted((i * n + a, i * n + b))))
    for i, u, j, v in pairs:
        for a, b in zip(u, v):
            edge = tuple(sorted((i * n + a, j * n + b)))
            assert edge not in edges
            edges.add(edge)
    for a, b in edges:
        degrees[a] += 1
        degrees[b] += 1
    assert set(degrees) == {5}
    return pairs


def demands(n, r, pairs, signs):
    residual = [[0] * n for _ in range(r)]
    for (i, u, j, v), x in zip(pairs, signs):
        for a, b, z in zip(u, v, (x, -x)):
            residual[i][a] -= z
            residual[j][b] += z
    return residual


def moment(row):
    return sum(v * x for v, x in enumerate(row)) % 3


def check_fixture(n, r, trials, rng):
    pairs = graph(n, r, rng)
    at_root = [i for i, (a, _, b, _) in enumerate(pairs) if i >= r and 0 in (a, b)]
    number_changed = 0
    for _ in range(trials):
        start = rng.choice((1, -1))
        signs = [start * (-1) ** i for i in range(r)]
        signs += [rng.choice((1, -1)) for _ in pairs[r:]]
        initial = demands(n, r, pairs, signs)
        assert not moment(initial[0]) and all(moment(d) for d in initial[1:])
        if path_square_flow(initial[0]) is None:
            number_changed += 1
            for a, b in combinations(at_root, 2):
                # Hold every other physical transfer fixed.
                found = False
                old = (signs[a], signs[b])
                for signs[a], signs[b] in product((1, -1), repeat=2):
                    if path_square_flow(demands(n, r, pairs, signs)[0]) is not None:
                        found = True
                        break
                if found:
                    break
                signs[a], signs[b] = old
            assert found
        residual = demands(n, r, pairs, signs)
        for row in residual:
            inside = path_square_flow(row)
            assert inside is not None
            for a, b, value in inside:
                assert value in (1, -1)
                row[a] -= value
                row[b] += value
            assert all(x % 3 == 0 for x in row)
    return number_changed



def conserves(row):
    inside = path_square_flow(row)
    if inside is None:
        return False
    total = row.copy()
    for a, b, x in inside:
        total[a] -= x
        total[b] += x
    return all(x % 3 == 0 for x in total)


def two_triangles():
    # Two active negative triangles, with a complete bipartite conflict graph.
    # Every choice of one root from each part shares one actual silent pair.
    pairs = []
    for start in (0, 3):
        for i in range(3):
            pairs.append((start + i, (1, 2), start + (i + 1) % 3, (1, 2)))
    pairs.extend((i, (0, 3), j, (3, 0) if (i + j) % 2 else (0, 3))
                 for i in range(3) for j in range(3, 6))
    checked = 0
    for outside in product((1, -1), repeat=9):
        signs = [1, -1, 1, 1, -1, 1] + list(outside)
        locked = set()
        for root in (0, 3):
            incident = [idx for idx, (a, _, b, _) in enumerate(pairs)
                        if idx >= 6 and root in (a, b)]
            available = set(incident) - locked
            assert len(available) >= 2
            x, y = sorted(available)[:2]
            for signs[x], signs[y] in product((1, -1), repeat=2):
                if conserves(demands(4, 6, pairs, signs)[root]):
                    break
            else:
                raise AssertionError('unavailable forest repair')
            locked.update(incident)
        assert all(map(conserves, demands(4, 6, pairs, signs)))
        checked += 1
    return checked


def doubled_path():
    # Distinct ear-spine dipoles at the middle; each doubled link is negative.
    pairs = [(0, (1, 2), 1, (0, 1)), (0, (1, 2), 1, (3, 2)),
             (1, (0, 1), 2, (1, 2)), (1, (3, 2), 2, (1, 2))]
    for index in (0, 2):
        a, u, b, v = pairs[index + 1]
        # Make the coefficients on the two links have opposite sign products.
        products = []
        for _, left, _, right in pairs[index:index + 2]:
            products.append(-(left[0] - left[1]) * (right[0] - right[1]) % 3)
        if products[0] == products[1]:
            pairs[index + 1] = (a, u, b, v[::-1])
    possible = [demands(4, 3, pairs, signs) for signs in product((1, -1), repeat=4)]
    possible = [res for res in possible if moment(res[0]) and not moment(res[1]) and moment(res[2])]
    assert len(possible) == 4
    checked = 0
    for outside in product((1, -1), repeat=7):
        residual = (sum(outside[:3]), outside[3], sum(outside[4:]))
        for rows in possible:
            adjusted = [[row[0] + h, row[1], row[2], row[3] - h]
                        for row, h in zip(rows, residual)]
            if all(map(conserves, adjusted)):
                break
        else:
            raise AssertionError('missing a fixed silent boundary')
        checked += 1
    return checked


def main():
    print(f"Checked {two_triangles()} double-triangle signings and {doubled_path()} doubled-path boundaries.")
    rng = Random(3755)
    trials = 0
    repairs = 0
    for n, r, count in ((4, 8, 160), (4, 16, 60), (6, 14, 35),
                        (12, 22, 16), (18, 28, 8), (24, 34, 8), (30, 40, 6)):
        repairs += check_fixture(n, r, count, rng)
        trials += count
    assert repairs > 100
    print(f"Checked {trials} full physical flows, including {repairs} initially missing root rows.")
    print("Largest fixture: 40 connected regions, 1,200 quintic sites and 3,000 physical edges.")


if __name__ == "__main__":
    main()
