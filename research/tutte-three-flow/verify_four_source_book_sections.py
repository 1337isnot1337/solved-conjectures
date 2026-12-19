"""Compare four-source unit-capacity routing with the exact bridge criterion."""

from random import Random

from verify_two_source_diamond_transfers import route


def reachable(neighbors, start, excluded=None):
    excluded = {excluded} if not isinstance(excluded, tuple) else set(excluded)
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for v, edge in neighbors[u]:
            if edge not in excluded and v not in seen:
                seen.add(v)
                stack.append(v)
    return seen


def check(arcs, books, interiors):
    sinks = list(range(4 + books + interiors, 10 + 3 * books + interiors))
    neighbors = [[] for _ in range(sinks[-1] + 1)]
    for i, (a, b) in enumerate(arcs):
        neighbors[a].append((b, i))
        neighbors[b].append((a, i))
    all_sites = set(range(len(neighbors)))
    if reachable(neighbors, 0) != all_sites:
        return None
    isolatable = set()
    triangles = set(range(4))
    for i, (a, b) in enumerate(arcs):
        shore = reachable(neighbors, a, i)
        if b not in shore:
            for side in (shore, all_sites - shore):
                if len(side & triangles) == 1:
                    isolatable.update(side & triangles)
    for inactive in triangles:
        sources = sorted(triangles - {inactive}) + list(range(4, 4 + books))
        try:
            used = route(arcs, sources, sinks)
        except AssertionError:
            assert inactive in isolatable
            continue
        assert inactive not in isolatable
        balance = [0] * len(neighbors)
        for i in used:
            a, b = arcs[i]
            balance[a] += 1
            balance[b] -= 1
        assert all(balance[i] == (2 if i in sources else -1 if i in sinks else 0) for i in all_sites)
    return len(isolatable)


def verify_odd_cuts():
    rng = Random(43754)
    tested = rejected = 0
    for books in range(5):
        for k in range(10):
            triangles = list(range(4))
            four = list(range(4, 4 + books))
            diamonds = list(range(4 + books, 4 + books + k))
            sinks = list(range(4 + books + k, 10 + 3 * books + k))
            starts = triangles * 3 + four * 4 + diamonds * 2
            ends = diamonds * 2 + sinks * 2
            for _ in range(15):
                count = check(list(zip(starts, rng.sample(ends, len(ends)))), books, k)
                if count is not None:
                    tested += 1
                    rejected += count
    assert tested > 400 and rejected > 0
    print(tested, "connected incidence networks;", 4*tested,
          "choice-of-source tests;", rejected, "bridge-forbidden choices")


def verify_even_interfaces(rng):
    from itertools import combinations
    checked = eligible = 0
    for count in (4, 8, 12):
        for marks in (0, 1, 2):
            for _ in range(24):
                k = rng.randrange(5)
                triangles = list(range(count))
                special = list(range(count, count + marks))
                transits = list(range(count + marks, count + marks + k))
                first = count + marks + k
                terminals = list(range(first, first + 3*count//2 + marks))
                starts = triangles*3 + special*3 + transits*2
                ends = terminals*2 + special + transits*2
                arcs = list(zip(starts, rng.sample(ends, len(ends))))
                size = terminals[-1] + 1
                neighbors = [[] for _ in range(size)]
                for i, (u, v) in enumerate(arcs):
                    neighbors[u].append((v, i))
                    neighbors[v].append((u, i))
                if any(len(reachable(neighbors, 0, i)) != size for i in range(len(arcs))):
                    continue
                # Supply one unit at each exceptional interface using a two-unit
                # auxiliary source whose other unit must enter a private sink.
                extra_sources = list(range(size, size + marks))
                extra_sinks = list(range(size + marks, size + 2*marks))
                augmented = arcs + list(zip(extra_sources, special)) + list(zip(extra_sources, extra_sinks))
                possible = 0
                for inactive in combinations(triangles, count//4):
                    sending = [t for t in triangles if t not in inactive] + extra_sources
                    try:
                        route(augmented, sending, terminals + extra_sinks)
                    except AssertionError:
                        continue
                    possible += 1
                    if count > 4:
                        break
                assert possible and (count != 4 or possible == 4)
                checked += 1
                eligible += marks > 0
    assert checked >= 40 and eligible > 10
    return checked


def verify_six_odd(rng):
    from itertools import combinations
    tested = 0
    for k in range(6):
        triangles = set(range(5))
        special = 5
        diamonds = list(range(6, 6+k))
        sinks = list(range(6+k, 14+k))
        starts = list(triangles)*3 + [special]*3 + diamonds*2
        ends = [special]*2 + sinks*2 + diamonds*2
        for _ in range(24):
            arcs = list(zip(starts, rng.sample(ends, len(ends))))
            neighbors = [[] for _ in range(14 + k)]
            for i, (u, v) in enumerate(arcs):
                neighbors[u].append((v, i))
                neighbors[v].append((u, i))
            all_sites = set(range(len(neighbors)))
            if reachable(neighbors, 0) != all_sites:
                continue
            singletons = set()
            triples = set()
            forbidden_pairs = set()
            nonbridges = []
            for i in range(len(arcs)):
                shore = reachable(neighbors, special, i)
                if shore == all_sites:
                    nonbridges.append(i)
                    continue
                away = frozenset((all_sites-shore) & triangles)
                if len(away) == 1:
                    singletons.update(away)
                if len(away) == 3:
                    triples.add(away)
            for pair in combinations(nonbridges, 2):
                shore = reachable(neighbors, special, pair)
                if len(shore & triangles) == 1:
                    forbidden_pairs.update(shore & triangles)
            assert len(triples) <= 1 and len(forbidden_pairs) <= 2
            candidates = set(next(iter(triples), triangles)) - singletons - forbidden_pairs
            if len(singletons) <= 2:
                assert candidates
            for inactive in triangles:
                try:
                    route(arcs, sorted(triangles-{inactive}), sinks)
                except AssertionError:
                    assert inactive not in candidates
                else:
                    assert inactive in candidates
            tested += 1
    return tested


def verify_eight_site_bank():
    from itertools import combinations, product
    from verify_two_source_diamond_transfers import boundary_rows
    # Native vertex order is E, x, y, z, w, F, A, B.
    faces = [(0,1,6),(1,2,6),(2,6,7),(3,6,7),(3,4,7),(4,5,7)]
    edges = sorted({tuple(sorted(edge)) for face in faces for edge in combinations(face,2)})
    words = boundary_rows(edges, 8)

    def signed_transfer(incoming, outgoing):
        current = [v for v in incoming if v]
        demand = [v for v in outgoing if v]
        return (sorted(current) == sorted(demand)
                and (len(current) < 2 or sum(current) == 0))

    accepted = set()
    total = 0
    for x, w, y, z, ear_e, ear_f, pq, pr, qu, ru in product((-1,0,1), repeat=10):
        if not (signed_transfer((x,w),(pq,pr)) and signed_transfer((y,pq),(ear_e,qu))
                and signed_transfer((z,pr),(ru,)) and signed_transfer((qu,ru),(ear_f,))):
            continue
        row = tuple(v % 3 for v in (ear_e,-x,-y,-z,-w,ear_f,0,0))
        assert row in words
        accepted.add(row)
        total += 1
    return total, len(accepted)


def verify_separate_fans():
    from itertools import combinations, product
    from verify_two_source_diamond_transfers import boundary_rows
    total = 0
    for rim in (4,5):
        edges = [(i,i+1) for i in range(rim-1)] + [(i,rim) for i in range(rim)]
        words = boundary_rows(edges, rim+1)
        # Optional outer inputs, the compulsory private input (smaller fan),
        # and the middle input on the protected site (taller fan).
        inputs = (1,2,4) if rim == 4 else (1,2,3)
        for count in range(3):
            for occupied in combinations(inputs,count):
                if rim == 4 and 4 not in occupied:
                    continue
                for destinations in combinations((0,rim-1), count):
                    for signs in product((-1,1),repeat=count):
                        if count < 2:
                            orders = [destinations]
                        elif rim == 4:
                            orders = [(3,0) if occupied[0] == 1 else (0,3)]
                        elif occupied == (1,3):
                            orders = [(4,0)]
                        else:
                            orders = [destinations, destinations[::-1]]
                        for order in orders:
                            row = [0]*(rim+1)
                            for start,end,sign in zip(occupied,order,signs):
                                row[start] -= sign
                                row[end] += sign
                            assert tuple(v % 3 for v in row) in words
                            total += 1
    return total


def tree_token_matching(edges, order, protected):
    def components(sites):
        pending = set(sites)
        groups = []
        while pending:
            group = {pending.pop()}
            while True:
                adjacent = {v for edge in edges if group.intersection(edge)
                            for v in edge if v in pending}
                if not adjacent:
                    break
                pending.difference_update(adjacent)
                group.update(adjacent)
            groups.append(group)
        return groups

    trees = []
    for group in components(protected):
        internal = sum(u in group and v in group for u, v in edges)
        if internal > len(group):
            return False
        if internal < len(group):
            trees.append(group)
    neighbors = [set() for tree in trees]
    for group in components(set(range(order)) - protected):
        touches = sum(bool(group.intersection(edge)) for edge in edges)
        attached = [i for i, tree in enumerate(trees)
                    if any(group.intersection(edge) and tree.intersection(edge) for edge in edges)]
        for i in attached:
            neighbors[i].update(j for j in attached if j != i)
        if (touches - len(group)) % 2:
            token = len(neighbors)
            neighbors.append(set(attached))
            for i in attached:
                neighbors[i].add(token)

    def match(pending):
        if not pending:
            return True
        first = min(pending, key=lambda i: len(pending & neighbors[i]))
        return any(match(pending - {first, other}) for other in pending & neighbors[first])

    return match(set(range(len(neighbors))))


def verify_protected_sets():
    rng = Random(306521)
    tested = 0
    for order in (4, 6, 8):
        for _ in range(12):
            # Include parallel edges; take the cycle and a random perfect matching.
            perm = list(range(order))
            rng.shuffle(perm)
            edges = [(i,(i+1) % order) for i in range(order)]
            edges += list(zip(perm[::2],perm[1::2]))
            accepted = set()
            for orient in range(1 << len(edges)):
                degree = [0]*order
                for e, ends in enumerate(edges):
                    degree[ends[(orient >> e) & 1]] += 1
                if all(d % 2 for d in degree):
                    ones = sum(1 << i for i,d in enumerate(degree) if d == 1)
                    sub = ones
                    while True:
                        accepted.add(sub)
                        if not sub:
                            break
                        sub = (sub-1) & ones
            for mask in range(1 << order):
                protected = {i for i in range(order) if (mask >> i) & 1}
                assert tree_token_matching(edges, order, protected) == (mask in accepted)
                tested += 1
    return tested


def verify_bridgeless_substitution():
    from itertools import product
    tested = 0
    # Contract each exterior component to one site. Check the terminal partitions
    # of the bridgeless unsplit graph; there are no singleton contact components.
    for labels in product(range(3), repeat=6):
        if list(dict.fromkeys(labels)) != list(range(max(labels)+1)):
            continue
        if any(labels.count(i) < 2 for i in set(labels)):
            continue
        p = max(labels) + 1
        q, r, u = p+1, p+2, p+3
        # Labelling of outside contacts is x,w,y,z,E,F.
        edges = list(zip(labels,(p,p,q,r,q,u))) + [(p,q),(p,r),(q,u),(r,u)]
        size = p + 4
        neighbors = [[] for i in range(size)]
        for i,(left,right) in enumerate(edges):
            neighbors[left].append((right,i))
            neighbors[right].append((left,i))
        assert all(len(reachable(neighbors, 0, i)) == size for i in range(len(edges)))
        tested += 1
    return tested


if __name__ == '__main__':
    verify_odd_cuts()
    print(verify_even_interfaces(Random(53475)), "bridgeless networks with up to twelve odd triangles")
    print(verify_six_odd(Random(33575)), "six-odd-site cut tests against integral routing for all five choices")
    total, distinct = verify_eight_site_bank()
    print(total, "signed four-cycle transfers,", distinct, "distinct native boundary rows")
    print(verify_protected_sets(), "prescribed sets compared with every cubic orientation")
    print(verify_bridgeless_substitution(), "exterior partitions for the bridgeless four-cycle substitution")
    print(verify_separate_fans(), "normalized separate-fan boundary rows in the physical graph")
