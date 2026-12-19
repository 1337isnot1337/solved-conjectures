"""Compare triangle-bank transfer tests with physical ternary orientations."""

from itertools import combinations, product
from verify_triangle_tree_boundary_paths import color_paths, triangle_trees


def routing_data(n, edges):
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    parents = {0: (-1, -1)}
    order = [0]
    for v in order:
        for nxt, edge in adjacency[v]:
            if nxt not in parents:
                parents[nxt] = (v, edge)
                order.append(nxt)
    assert len(order) == n
    tree = {edge for _, edge in parents.values()}
    return order, parents, [edge for i, edge in enumerate(edges) if i not in tree]


def attains(data, demand):
    order, parents, chords = data
    for signs in product((-1, 1), repeat=len(chords)):
        needed = list(demand)
        for (u, v), sign in zip(chords, signs):
            needed[u] -= sign
            needed[v] += sign
        for v in reversed(order[1:]):
            if needed[v] % 3 == 0:
                break
            needed[parents[v][0]] += needed[v]
        else:
            if needed[0] % 3 == 0:
                return True
    return False


def check_pairs():
    count = bad_count = 0
    for n in range(3, 7):
        for faces, edges, colours in triangle_trees(n):
            count += 1
            paths = color_paths(faces, colours)
            data = routing_data(n, sorted(edges))
            forbidden = []
            for a, b in combinations(range(n), 2):
                demand = [0] * n
                demand[a], demand[b] = 1, -1
                misses = not attains(data, demand)
                assert misses == (paths.get((a, b)) == (1 << len(faces)) - 1)
                if misses:
                    forbidden.append((a, b))
                    assert all(sum(v in e for e in edges) == 2 for v in (a, b))
            assert len(forbidden) <= 1
            bad_count += len(forbidden)
    return count, bad_count


def triangle(a, b, c):
    return [(a, b), (a, c), (b, c)]


def diamond(a, b, ear1, ear2):
    return triangle(a, b, ear1) + [(a, ear2), (b, ear2)]


def check_forest():
    # Four arms meet in a diamond; arm 6 has its forbidden ears at both ends.
    bank = diamond(0, 1, 2, 3)
    arms = triangle(0, 4, 5) + diamond(7, 8, 2, 6) + triangle(3, 9, 10) + triangle(1, 11, 12)
    full = routing_data(13, bank + arms)
    core = routing_data(4, bank)
    bare = [(4, 6), (6, 9), (9, 11), (11, 4)]
    accepted = 0
    for signs in product((-1, 0, 1), repeat=4):
        demand = [0] * 13
        for (a, b), sign in zip(bare, signs):
            demand[a] -= sign
            demand[b] += sign
        central = [demand[x] for x in (4, 11, 6, 9)]
        predicted = demand[6] % 3 == 0 and attains(core, central)
        assert attains(full, demand) == predicted
        accepted += predicted
    return accepted


def check_rainbow():
    edges = list(combinations(range(4), 2))
    trees = [set(subset) for subset in combinations(range(6), 3)
             if len({x for j in subset for x in edges[j]}) == 4]
    assert any(a.isdisjoint(b) for a in trees for b in trees)
    choices = [[()] + list(combinations([i for i, e in enumerate(edges) if v in e], 2))
               for v in range(4)]
    trials = 0
    for pairs in product(*choices):
        marked = [i for pair in pairs for i in pair]
        if len(set(marked)) != len(marked):
            continue
        assert any(all(not p or not set(p) <= t for p in pairs) for t in trees)
        trials += 1
    return trials



def check_strips():
    trials = missed = 0
    for r in range(1, 6):
        x = list(range(r + 1))
        y = list(range(r + 1, 2 * r + 2))
        edges = set()
        for j in range(1, r + 1):
            edges.update(tuple(sorted(e)) for e in diamond(y[j - 1], y[j], x[j - 1], x[j]))
        data = routing_data(2 * r + 2, sorted(edges))
        owners = x + [y[0], y[-1]]
        missed_by_faces = set()
        for coeff in product((-1, 1), repeat=2 * r):
            demand = [0] * (2 * r + 2)
            for j in range(1, r + 1):
                a, b = coeff[2 * j - 2:2 * j]
                demand[x[j - 1]] += a
                demand[x[j]] += b
                demand[y[j - 1]] += a + b
                demand[y[j]] += a + b
            if all(demand[v] % 3 == 0 for v in y[1:-1]):
                missed_by_faces.add(tuple(demand[v] % 3 for v in owners))
        assert len(missed_by_faces) == 2 ** r + 2
        for first in product(range(3), repeat=len(owners) - 1):
            on_owners = first + ((-sum(first)) % 3,)
            is_missed = on_owners in missed_by_faces
            if r <= 4:
                demand = [0] * (2 * r + 2)
                for v, b in zip(owners, on_owners):
                    demand[v] = b
                assert is_missed == (not attains(data, demand))
            if is_missed:
                assert all(sum(on_owners[:i + 1]) % 3 for i in range(r))
                assert all(sum(on_owners[i:r + 1]) % 3 for i in range(1, r + 1))
            trials += 1
            missed += is_missed
        for i in range(1, r):
            shore = set(x[:i + 1] + y[1:i + 1])
            assert sum((a in shore) != (b in shore) for a, b in edges) == 6
            assert len(shore) == 2 * i + 1
            assert 2 * r + 2 - len(shore) == 2 * (r - i) + 1
    return trials, missed


if __name__ == '__main__':
    n, missed = check_pairs()
    print(f'{n} triangle trees, {missed} physical forbidden dipoles.')
    print(f'{check_forest()} successful among 81 transfer assignments checked against the whole graph.')
    print(f'{check_rainbow()} local forbidden-pair systems checked on a two-tree network.')
    trials, missed = check_strips()
    print(f'{trials} balanced diamond-chain owner demands, {missed} missed; every prefix and physical frontier checked.')
