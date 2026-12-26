"""Exact replay of signed matching potentials on a quintic five-edge-connected graph."""
from collections import Counter
from itertools import product


VERTICES = tuple(range(6))
MATCHING = ((2, 3), (0, 4), (1, 5))
ORDINARY = ((0, 2),) * 2 + ((1, 3),) * 2 + ((2, 4),) * 2 + ((3, 5),) * 2
ORDINARY += ((0, 1), (1, 0), (4, 5), (5, 4))
EDGES = ORDINARY + MATCHING


def crosses(edge, shore):
    u, v = edge
    return (u in shore) != (v in shore)


def connected(shore):
    reached = {next(iter(shore))}
    while True:
        expanded = reached | {v for e in EDGES if set(e) & reached for v in e if v in shore}
        if reached == expanded:
            return reached == shore
        reached = expanded


def orientations():
    for bits in product((0, 1), repeat=len(ORDINARY)):
        arcs = tuple((v, u) if bit else (u, v) for (u, v), bit in zip(ORDINARY, bits))
        degrees = Counter(u for u, v in arcs)
        if all(degrees[u] + degrees[v] == 4 for u, v in MATCHING):
            yield arcs, tuple(degrees[u] for u, v in MATCHING)


def native_signs():
    result = set()
    for bits in product((0, 1), repeat=len(EDGES)):
        degrees = Counter(edge[bit] for edge, bit in zip(EDGES, bits))
        if all(degrees[v] in (1, 4) for v in VERTICES):
            result.add(tuple(1 if degrees[v] == 4 else -1 for v in VERTICES))
    return result


def distances(arcs):
    values = [0] * len(VERTICES)
    for _ in VERTICES:
        changed = False
        for u, v, cost in arcs:
            if values[v] > values[u] + cost:
                values[v] = values[u] + cost
                changed = True
        if not changed:
            return tuple(x - min(values) for x in values)
    return None


def check_row(arcs, profile, weights, profiles, all_signs):
    score = lambda row: sum(w for k, w in zip(row, weights) if k != 2)
    locally_best = all(
        score(other) <= score(profile)
        for other in profiles if all(abs(a-b) <= 1 for a, b in zip(other, profile))
    )
    missing = [i for i, (k, w) in enumerate(zip(profile, weights)) if k == 2 and w]
    feasible = []
    for signs in product((-1, 1), repeat=len(missing)):
        desired = dict(zip(missing, signs))
        costs = [(u, v, 0) for u, v in arcs]
        completion = [0] * len(VERTICES)
        for i, ((u, v), k, w) in enumerate(zip(MATCHING, profile, weights)):
            if k in (0, 1):
                u, v = v, u
            completion[u] = desired.get(i, 1)
            completion[v] = -completion[u]
            if i in missing:
                gap = w * desired[i]
                costs += [(u, v, -gap), (v, u, gap)]
            elif k in (1, 3):
                costs += [(u, v, 0), (v, u, w)]
            else:
                costs += [(u, v, 0), (v, u, 0)]
        potential = distances(costs)
        feasible.append(potential is not None)
        if potential is not None and weights == (1, 1, 1):
            for j in range(1, max(potential) + 1):
                shore = {v for v in VERTICES if potential[v] >= j}
                z = sum(crosses(MATCHING[i], shore) for i in missing)
                width = sum(crosses(edge, shore) for edge in EDGES)
                assert 3 * sum(completion[v] for v in shore) - width == 2*z
            for actual in all_signs:
                difference = sum((a-b)*h for a, b, h in zip(completion, actual, potential))
                assert 3*difference >= 2*len(missing)
    assert all(feasible) == locally_best
    if not locally_best:
        return False
    for other in profiles:
        gain = sum(weights[i]*abs(other[i]-2) for i in missing)
        payment = 0
        for k, new, w in zip(profile, other, weights):
            if k == 3:
                payment += w * max(0, k-new)
            elif k == 1:
                payment += w * max(0, new-k)
        assert gain <= payment
    for i in missing:
        for u in MATCHING[i]:
            witnesses = []
            for mask in range(1, (1 << len(VERTICES)) - 1):
                shore = {v for v in VERTICES if mask >> v & 1}
                if u not in shore or not crosses(MATCHING[i], shore):
                    continue
                opposite = set(VERTICES) - shore
                if not connected(shore) or not connected(opposite):
                    continue
                if any(y in shore and x not in shore for x, y in arcs):
                    continue
                trace = {j for j, edge in enumerate(MATCHING) if crosses(edge, shore)}
                for j in trace - {i}:
                    a, b = MATCHING[j]
                    if weights[j] == 0 or profile[j] not in (1, 3):
                        break
                    if (a if profile[j] == 3 else b) not in shore:
                        break
                else:
                    width = sum(crosses(edge, shore) for edge in EDGES)
                    assert width == 3*len(trace) - 2
                    for side in (shore, opposite):
                        internal = sum(a in side and b in side for a, b in EDGES)
                        assert (internal-len(side)+1) % 3 == 2
                    witnesses.append(shore)
            assert witnesses
    return bool(missing)


def main():
    for mask in range(1, (1 << len(VERTICES)) - 1):
        shore = {v for v in VERTICES if mask >> v & 1}
        assert sum(crosses(edge, shore) for edge in EDGES) >= 5
    rows = tuple(orientations())
    profiles = {profile for _, profile in rows}
    signs = native_signs()
    weights_list = tuple(product((0, 1, 2), repeat=len(MATCHING)))
    local_failures = sum(
        check_row(arcs, profile, weights, profiles, signs)
        for arcs, profile in rows for weights in weights_list
    )
    full = sum(2 not in profile for _, profile in rows)
    assert (len(rows), len(profiles), len(signs), full) == (346, 35, 14, 32)
    assert check_row(ORDINARY, (2, 3, 3), (1, 1, 1), profiles, signs)
    print(f"{len(rows)} orientations, {len(profiles)} outdegree profiles, {full} full lifts")
    print(f"{len(signs)} native divergence sign vectors, {len(weights_list)} weight vectors")
    print(f"{local_failures} locally optimal orientation/weight pairs with a missing target")


if __name__ == "__main__":
    main()
