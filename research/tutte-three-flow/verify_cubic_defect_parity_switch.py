"""Verify both outdegree parities with actual currents on a girth-ten cubic defect graph."""

from itertools import product
from random import Random

from verify_cubic_branch_networks import girth
from verify_quartic_parity_responses import distances, edges, spanning_tree


def packing_bound():
    admitted = []
    for q in range(7):
        for epsilon in range(q + 1):
            for r in range(7 - q - epsilon):
                supply = 3*q - epsilon + r
                for b in range(supply // 2 + 1):
                    for loss in range(min(r, b) + 1):
                        for g in range((supply - b - loss) // 3 + 1):
                            order = q + b + g
                            if 2*order >= 7*q - 2*epsilon - loss:
                                assert q <= 3 and order <= 11
                                admitted.append(order)
    return len(admitted), max(admitted)


def orient(currents, u, incidence, sign):
    assert currents.get((u, incidence), sign) == sign
    currents[u, incidence] = sign
    if incidence >= 0:
        currents[incidence, u] = -sign


def choose_total(currents, graph, u, targets):
    incidences = list(graph[u]) + list(range(len(graph[u]) - 5, 0))
    outgoing = sum(currents.get((u, x)) == 1 for x in incidences)
    free = [x for x in incidences if (u, x) not in currents]
    for target in targets:
        if outgoing <= target <= outgoing + len(free):
            for i, x in enumerate(free):
                orient(currents, u, x, 1 if i < target - outgoing else -1)
            return target
    raise AssertionError((u, outgoing, free, targets))


def give_relation(currents, u, incidences, same):
    left, right = incidences
    relative = 1 if same else -1
    left_value = currents.get((u, left), relative * currents.get((u, right), 1))
    orient(currents, u, left, left_value)
    orient(currents, u, right, relative * left_value)


def both_parities(graph, requests, rng):
    currents = {}
    for u, bank in enumerate(requests):
        for i, sign in enumerate(bank, 1):
            orient(currents, u, -i, sign)
    effective = [set(row) | {-i-1 for i in range(len(requests[u]))} for u, row in enumerate(graph)]
    hard = {u for u, row in enumerate(effective) if len(row) >= 4}
    processed = set()
    for root in sorted(hard):
        if root in processed:
            continue
        forest = [root]
        processed.add(root)
        for u in forest:
            assert sum((u, v) in currents for v in effective[u]) <= 3
            choose_total(currents, graph, u, (1, 4))
            for v in sorted((graph[u] & hard) - processed):
                processed.add(v)
                forest.append(v)
    good = {u for u, row in enumerate(effective) if u not in hard and
            sum((u, v) in currents for v in row) <= 1}
    low = next((u for u in sorted(good) if len(effective[u]) <= 2), None)
    switch = None
    if low is not None:
        if len(effective[low]) == 2:
            give_relation(currents, low, sorted(effective[low]), False)
    else:
        switch = next((u, v) for u in sorted(good) for v in sorted(good & graph[u]) if u < v)
        x, y = switch
        give_relation(currents, x, sorted(effective[x] - {y}), False)
        give_relation(currents, y, sorted(effective[y] - {x}), True)
    for u, row in enumerate(graph):
        for v in row:
            if (u, v) not in currents:
                orient(currents, u, v, rng.choice((-1, 1)))
    totals = []
    for toggle in (False, True):
        realized = currents.copy()
        if toggle and switch is not None:
            x, y = switch
            realized[x, y], realized[y, x] = realized[y, x], realized[x, y]
        outdegrees = []
        for u, row in enumerate(graph):
            targets = ((4 if toggle else 1),) if u == low else (1, 4)
            outdegrees.append(choose_total(realized, graph, u, targets))
            assert all(realized[u, v] == -realized[v, u] for v in row)
            assert all(realized[u, -i-1] == sign for i, sign in enumerate(requests[u]))
        totals.append(outdegrees)
    assert sum(totals[0]) % 2 != sum(totals[1]) % 2
    assert sum(a != b for a, b in zip(*totals)) == 1


def double_stars(graph):
    # All owner sites have degree three. Compute characters over a cycle basis
    # and check every maximal family of edges at pairwise line distance <= 2.
    sites = set(range(len(graph)))
    bank = edges(graph, sites)
    order, parent = spanning_tree(graph, sites)
    tree = {tuple(sorted((v, parent[v]))) for v in order[1:]}
    labels = {}
    excess = [0] * len(graph)
    for i, e in enumerate(e for e in bank if e not in tree):
        labels[e] = 1 << i
        for u in e:
            excess[u] ^= 1 << i
    for v in reversed(order[1:]):
        labels[tuple(sorted((v, parent[v])))] = excess[v]
        excess[parent[v]] ^= excess[v]
    singles = set(labels.values())
    assert 0 not in singles and len(singles) == len(bank)
    frequencies = {}
    near = {e: set() for e in bank}
    distant = []
    for i, e in enumerate(bank):
        ends = {e[0], e[1]} | graph[e[0]] | graph[e[1]]
        for d in bank[i+1:]:
            character = labels[e] ^ labels[d]
            frequencies[character] = frequencies.get(character, 0) + 1
            if ends.intersection(d):
                near[e].add(d)
                near[d].add(e)
            else:
                distant.append(character)
    assert all(v not in singles and frequencies[v] == 1 for v in distant)
    covers = [{e for e in bank if u in e or v in e} for u, v in bank]
    def maximal(clique, possible, previous):
        if not possible and not previous:
            assert any(clique <= cover for cover in covers)
            return 1
        pivot = max(possible | previous, key=lambda e: len(possible & near[e]))
        count = 0
        for e in list(possible - near[pivot]):
            count += maximal(clique | {e}, possible & near[e], previous & near[e])
            possible.remove(e)
            previous.add(e)
        return count
    return len(distant), maximal(set(), set(bank), set())


if __name__ == '__main__':
    accepted, maximum = packing_bound()
    shifts = (17, -9, 37, -37, 9, -17)
    graph = [{(v-1) % 90, (v+1) % 90, (v+shifts[v % 6]) % 90} for v in range(90)]
    assert all(v in graph[w] for v, row in enumerate(graph) for w in row)
    assert girth(graph) == 10
    dist = [distances(graph, u) for u in range(90)]
    rng = Random(375)
    tested = 0
    for sample in range(24):
        groups = []
        for part in range(2):
            group = [groups[0][0]] if part and sample % 2 else []
            while len(group) < 3:
                group.append(rng.choice([v for v in range(90) if all(dist[u][v] >= 5 for u in group)]))
            groups.append(group)
        for signs in product((-1, 1), repeat=6):
            requests = [[] for _ in graph]
            for u, sign in zip(groups[0] + groups[1], signs):
                requests[u].append(sign)
            both_parities(graph, requests, rng)
            tested += 1
    print(f'{tested} signed six-pin patterns give both outdegree parities on 90 sites of cycle rank 46')
    print(f'{accepted} integer packing profiles checked, maximum order {maximum}')
    distant, cliques = double_stars(graph)
    print(f'{distant} distant owner-edge pairs have unique quadratic characters; all {cliques} maximal nearby families lie in double stars')
