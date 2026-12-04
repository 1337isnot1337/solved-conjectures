"""Check local five-exit transshipments and restore integer flows on the ring family."""

from itertools import combinations

from verify_ternary_triple_restoration import divergence, integral_test


def local_currents(selected, flipped):
    # Six vertices numbered 0,1 at the center and 2,...,5 at the leaves.
    exits = [(-4 if flipped else 2) if j in selected else 0 for j in range(8)]
    tip_loads = [-5, -5, 0, 0] if flipped else [0]*4
    branches = [sum(exits[2*j:2*j+2])-tip_loads[j] for j in range(4)]
    central = (-10 if flipped else 5) - sum(branches[:2])
    second_load = 0 if flipped else 5
    assert sum(branches[2:])-central == second_load
    assert max(abs(x) for x in [central, *branches, *exits]) <= 4
    return [central, *branches, *exits]


def verify_ring(groups, chosen):
    n = 26*groups
    edges = []
    residual = []
    sigma = []
    for g, choice in enumerate(chosen):
        for cell in range(3):
            root = 26*g + 6*cell
            flipped = choice == cell
            sigma.extend([-1 if flipped else 1, 1, -1, -1, -1, -1])
            edges.append((root, root+1))
            edges.extend((root+j//2, root+2+j) for j in range(4))
            for j in range(8):
                target_group = (g+1) % groups if j == 7 and cell == 0 else g
                edges.append((root+2+j//2, 26*target_group+18+j))
            residual.extend(local_currents(set(range(5)), flipped))
        sigma.extend([1]*8)
    assert len(edges) == 3*n//2
    assert len({frozenset(edge) for edge in edges}) == len(edges)
    degrees = [0]*n
    target = [0]*n
    comparison = []
    for u, v in edges:
        degrees[u] += 1
        degrees[v] += 1
        if sigma[u] == sigma[v]:
            comparison.append(0)
            target[u] += 5*sigma[u]
            target[v] += 5*sigma[v]
        else:
            comparison.append(5*sigma[u])
    assert set(degrees) == {3}
    assert divergence(n, edges, residual) == target
    tripled = [x+y for x, y in zip(residual, comparison, strict=True)]
    assert max(map(abs, tripled)) <= 9
    assert divergence(n, edges, tripled) == [15*s for s in sigma]
    assert integral_test(n, edges, [], [], [5*s for s in sigma],
                         divergence(n, edges, [1]*len(edges)))
    return tuple(sigma)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for selected in combinations(range(8), 5):
        local_currents(selected, False)
        if set(range(4)).issubset(selected):
            local_currents(selected, True)
    groups = 12
    patterns = [[i % 3 for i in range(groups)], [(2*i+1) % 3 for i in range(groups)]]
    assert len({verify_ring(groups, pattern) for pattern in patterns}) == len(patterns)
    print("All unflipped five-exit profiles and four flipped-side choices carry the "
          "claimed loads. Two distinct signings reconstruct physical modular flows on "
          "the 312-vertex ring, with its cyclic bonds of width two.")
