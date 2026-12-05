"""Check unrestricted parity routing and physical currents on a 42-vertex graph."""

from itertools import permutations

from verify_ternary_triple_restoration import divergence


CORE = [(a, 3 + b) for a in range(3) for b in range(3)]
HOLES = [(26, 11), (22, 19), (6, 35), (9, 17), (30, 27), (39, 41),
         (10, 28), (32, 15), (33, 8), (40, 23), (21, 7), (31, 12),
         (38, 29), (24, 16), (20, 13), (18, 37), (36, 25), (34, 14)]
NATIVE = set(range(6))
ORDER = 42


def make_phase(perm):
    ordinary, odd, even = [], [], []
    for index, (a, b) in enumerate(CORE):
        sites = list(range(6 + 4 * index, 10 + 4 * index))
        for step, edge in enumerate(zip([a, *sites], [*sites, b])):
            ordinary.append(edge)
            # The native matching uses the two terminal segments on its strand.
            in_matching = (step % 2 == 0) == (perm[a] == b - 3)
            (even if in_matching else odd).append(edge)
    undirected = even + HOLES
    assert len({frozenset(e) for e in ordinary + HOLES}) == len(ordinary + HOLES)
    return ordinary, odd, undirected


def baseline(undirected):
    neighbors = [[] for _ in range(ORDER)]
    for a, b in undirected:
        neighbors[a].append(b)
        neighbors[b].append(a)
    assert all(len(adj) == (1 if v in NATIVE else 2) for v, adj in enumerate(neighbors))
    positive, negative, arcs = set(), set(), []
    for start in range(ORDER):
        if not neighbors[start]:
            continue
        path = [start]
        while neighbors[path[-1]]:
            v = path[-1]
            w = neighbors[v].pop()
            neighbors[w].remove(v)
            path.append(w)
        end = path[-1]
        if start in NATIVE:
            assert end in NATIVE
            if (start < 3) == (end < 3):
                (negative if start < 3 else positive).add(end)
            if start < 3:
                path.reverse()
        else:
            assert start == end
        arcs.extend(zip(path, path[1:]))
    assert len(arcs) == len(undirected)
    return arcs, positive, negative


def check_phase(perm):
    ordinary, odd, undirected = make_phase(perm)
    oriented, positive, negative = baseline(undirected)
    assert len(positive) == len(negative) == 1
    supply = [-1] * 3 + [1] * 3 + [0] * (ORDER - 6)
    actual = divergence(ORDER, oriented, [1] * len(oriented))
    assert [x - y for x, y in zip(supply, actual)] == [
        2 * (int(v in positive) - int(v in negative)) for v in range(ORDER)]
    residual = [edge[::-1] for edge in oriented] + odd
    neighbors = [[] for _ in range(ORDER)]
    for a, b in residual:
        neighbors[a].append(b)
    start, = positive
    end, = negative
    parent, queue = {start: None}, [start]
    for v in queue:
        for w in neighbors[v]:
            if w not in parent:
                parent[w] = v
                queue.append(w)
    if end not in parent:
        assert all(a not in parent or b in parent for a, b in residual)
        shore = set(range(ORDER)) - set(parent)
        imbalance = -sum(supply[v] for v in shore)
        boundary = sum((a in shore) != (b in shore) for a, b in undirected)
        incoming = sum(a not in shore and b in shore for a, b in odd)
        assert imbalance > boundary + 2 * incoming
        return None
    cur = end
    used = set()
    while cur != start:
        prev = parent[cur]
        used.add((prev, cur))
        cur = prev
    currents = {}
    for a, b in oriented:
        value = -1 if (b, a) in used else 1
        currents[a, b], currents[b, a] = value, -value
    for edge in odd:
        currents[edge] = 2 * int(edge in used)
    y = [1 + currents[e] for e in ordinary]
    j = [currents[e] for e in HOLES]
    assert all(0 <= v <= 3 for v in y) and all(abs(v) == 1 for v in j)
    assert {e for e, value in zip(ordinary, y) if value % 2} == set(odd)
    f = [3 - 2 * value for value in y] + [-2 * value for value in j]
    assert all(value % 5 for value in f)
    assert divergence(ORDER, ordinary + HOLES, f) == [-5 * value for value in supply]
    return len(used)


def main():
    answers = {perm: check_phase(perm) for perm in permutations(range(3))}
    successful = [(perm, length) for perm, length in answers.items() if length is not None]
    assert len(successful) == 1 and successful[0][0] == (0, 2, 1)
    print("All six ordinary perfect matchings have defect one. Five cut certificates "
          f"and one physical five-flow passed, using a directed path of {successful[0][1]} edges.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
