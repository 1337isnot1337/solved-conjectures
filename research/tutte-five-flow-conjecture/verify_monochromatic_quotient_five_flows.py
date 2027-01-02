"""Check physical flow counts against quotient coefficients and the bank transitions."""

from collections import Counter
from itertools import combinations

from verify_private_bisection_entropy import flows
from verify_ternary_triple_restoration import divergence


def quotient(vertices, edges, signs):
    adjacency = [[] for _ in range(vertices)]
    for u, v in edges:
        if signs[u] == signs[v]:
            adjacency[u].append(v)
            adjacency[v].append(u)
    index = [-1]*vertices
    parts = []
    for start in range(vertices):
        if index[start] >= 0:
            continue
        group = [start]
        index[start] = len(parts)
        for u in group:
            for v in adjacency[u]:
                if index[v] < 0:
                    index[v] = index[start]
                    group.append(v)
        if len(group) > 3 or sum(len(adjacency[u]) for u in group) != 2*(len(group)-1):
            return None
        parts.append(group)
    demand = [3-len(group) for group in parts]
    assert sum(signs[group[0]]*d for group, d in zip(parts, demand)) == 0
    rows = {i: [] for i, group in enumerate(parts) if signs[group[0]] == 1}
    for u, v in edges:
        a, b = index[u], index[v]
        if a != b:
            if a not in rows:
                a, b = b, a
            rows[a].append(b)
    return rows, demand


def coefficient(data):
    if data is None:
        return 0
    rows, original = data
    demand = original.copy()
    ordered = sorted(rows, key=lambda i: (demand[i], len(rows[i])))

    def complete(i):
        if i == len(ordered):
            return int(all(demand[j] == 0 for j in range(len(demand)) if j not in rows))
        u = ordered[i]

        def assign(pos, left):
            if left == 0:
                return complete(i+1)
            if pos == len(rows[u]):
                return 0
            v = rows[u][pos]
            result = 0
            for z in range(1+min(left, demand[v])):
                demand[v] -= z
                result += assign(pos+1, left-z)
                demand[v] += z
            return result
        return assign(0, demand[u])
    return complete(0)


def hall(data):
    if data is None:
        return False
    rows, demand = data
    owners = {}

    def augment(source, seen):
        for neighbor in rows[source]:
            for j in range(demand[neighbor]):
                slot = neighbor, j
                if slot in seen:
                    continue
                seen.add(slot)
                if slot not in owners or augment(owners[slot], seen):
                    owners[slot] = source
                    return True
        return False
    return all(augment(v, set()) for v in rows for _ in range(demand[v]))


def check_physical(n, edges):
    physical = Counter()
    representative = (0, 1, -3, 3, -1)
    for residues in flows(n, edges):
        target = divergence(n, edges, [representative[x] for x in residues])
        assert all(abs(x) == 5 for x in target)
        physical[tuple(x//5 for x in target)] += 1
    for side in combinations(range(n), n//2):
        signs = tuple(1 if u in side else -1 for u in range(n))
        data = quotient(n, edges, signs)
        assert coefficient(data) == physical[signs]
        assert hall(data) == bool(physical[signs])
    return sum(physical.values())


def check_bank(permutation):
    edges = []
    signs = []
    sockets = []
    for b, color in enumerate((1, -1)):
        root = 10*b
        signs.append(color)
        external = []
        for j in range(3):
            t = root+1+3*j
            edges.extend(((root, t), (t, t+1), (t+1, t+2), (t+2, t)))
            signs.extend((-color, color, color))
            external.extend((t+1, t+2))
        sockets.append(external)
    seams = [(u, sockets[1][j]) for u, j in zip(sockets[0], permutation)]
    edges += seams
    assert not hall(quotient(20, edges, signs))
    passing = 0
    for i, (u, v) in enumerate(seams):
        new = signs.copy()
        new[u] *= -1
        new[v] *= -1
        paired = (permutation[i] ^ 1) == permutation[i ^ 1]
        assert hall(quotient(20, edges, new)) == paired
        passing += paired
    return passing


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    cube = [(u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < u ^ bit]
    petersen = ([(i, (i+1) % 5) for i in range(5)] +
                [(i+5, 5+(i+2) % 5) for i in range(5)] +
                [(i, i+5) for i in range(5)])
    print("Physical counts agree coefficient by coefficient on the cube and Petersen:",
          check_physical(8, cube), check_physical(10, petersen))
    assert check_bank(tuple(range(6))) == 6
    assert check_bank((1, 2, 3, 4, 5, 0)) == 0
    print("Six threshold switches succeed for paired two-circuits, and none for the "
          "single Euler transition circuit, despite repairing both original cuts.")
