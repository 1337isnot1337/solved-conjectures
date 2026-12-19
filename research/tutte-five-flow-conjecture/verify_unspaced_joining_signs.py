"""Check prescribed joining currents by direct physical integer transshipment."""

from itertools import product

from verify_girth_twelve_cap_sections import JUMPS
from verify_ternary_triple_restoration import divergence, integral_test
from verify_two_flow_series_switching import realized_pairings
from verify_two_subdivision_signing_sectors import ODD


def pairings(marks):
    if not marks:
        yield []
    for j in range(1, len(marks)):
        for tail in pairings(marks[1:j] + marks[j+1:]):
            yield [(marks[0], marks[j]), *tail]


def distances(adj, starts):
    order = list(starts)
    dist = dict.fromkeys(order, 0)
    for u in order:
        for v in adj[u]:
            if v not in dist:
                dist[v] = dist[u] + 1
                order.append(v)
    return dist


def all_signs(n, edges, old_signs, marks, partitions):
    midpoint = {i: n + j for j, i in enumerate(marks)}
    ordinary = []
    for i, (u, v) in enumerate(edges):
        if i in midpoint:
            ordinary.extend(((u, midpoint[i]), (midpoint[i], v)))
        else:
            ordinary.append((u, v))
    order = n + len(marks)
    unit = divergence(order, ordinary, [1] * len(ordinary))
    target = [5*s for s in old_signs] + [0] * len(marks)
    checked = 0
    for pairs in partitions:
        joins = [(midpoint[a], midpoint[b]) for a, b in pairs]
        for signs in product((-1, 1), repeat=len(joins)):
            # The routed arms have signed divergence 2s at a new tail.
            # The solver checks its five-flow with -2s on the joins. Replacing
            # -2s by the congruent 3s gives exactly 5s at each new tail.
            assert integral_test(order, ordinary, joins, signs, target, unit)
            checked += 1
    return checked


def greedy_marks(edges, prefix, target, allowed):
    marks = list(prefix)
    owners = {u for i in marks for u in edges[i]}
    for i in allowed:
        if len(marks) == target:
            break
        if not owners.intersection(edges[i]):
            marks.append(i)
            owners.update(edges[i])
    assert len(marks) == target and len(owners) == 2 * target
    return marks


def arbitrary_divergences():
    # In the triangular prism open all four spokes of a four-cycle, plus
    # the edge joining the two outside sites. The five marks share owners.
    stars = [(a, b, -(a+b) % 5) for a, b in product(range(1, 5), repeat=2)
             if (a+b) % 5]
    words = set()
    for rim in product(range(1, 5), repeat=4):
        outward = [(rim[i-1]-rim[i]) % 5 for i in range(4)]
        if 0 in outward:
            continue
        for left, right in product(stars, repeat=2):
            arm = left[:2] + right[:2]
            word = tuple(-(a+b) % 5 for a,b in zip(outward, arm))
            words.add(word + (-(left[2]+right[2]) % 5,))
    assert len(words) == 5**4 and all(sum(word) % 5 == 0 for word in words)
    return len(words)


def check():
    n = 126
    edges = sorted({tuple(sorted((u, (u+d) % n))) for u in range(n)
                    for d in (1, JUMPS[u % len(JUMPS)])})
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
        assert (u+v) % 2 == 1
    old_signs = [1 - 2*(u % 2) for u in range(n)]
    far = max((v for v in range(1, n, 2)), key=distances(adj, [0]).get)
    cluster = []
    used = set()
    for center in (0, far):
        for v in sorted(adj[center]):
            w = min(adj[v] - {center} - used)
            cluster.append(edges.index(tuple(sorted((v, w)))))
            used.update((v, w))
    assert len(used) == 12
    matched, _ = realized_pairings(n, edges, [u%2 for u in range(n)], cluster,
                                   check_three_stars=True)
    three = all_signs(n, edges, old_signs, cluster, pairings(cluster))
    assert matched == 114 and three == 120

    # The companion switching replay checks girth 12 and second eigenvalue
    # <=sqrt(6)<49/20 by an integer matrix identity. A cyclic smaller shore
    # on <=16 sites has rank one (two independent cycles at girth 12 need
    # at least 17 sites); larger ones have width >8 by the spectral bound.
    assert 11 * 17 * (126-17) > 8 * 20 * 126
    owners = {u for i in cluster for u in edges[i]}
    distance = distances(adj, owners)
    nearby = sorted(range(len(edges)), key=lambda i: min(distance[u] for u in edges[i]))
    clustered_twelve = greedy_marks(edges, cluster, 12, nearby)
    joins = [list(zip(clustered_twelve[:6], clustered_twelve[6:])),
             list(zip(clustered_twelve[::2], clustered_twelve[1::2])),
             list(zip(clustered_twelve[:6], reversed(clustered_twelve[6:])))]
    six = all_signs(n, edges, old_signs, clustered_twelve, joins)
    assert six == 192

    # Create the nonbipartite native section by one prior reconnection at
    # distance at least four. Its cyclic width >=7 is checked in the companion
    # proof; a width <=6 source forest would have <=4 native sites.
    f = 0
    from_f = distances(adj, edges[f])
    g = next(i for i, ends in enumerate(edges) if min(from_f[u] for u in ends) >= 4)
    _, (native, row, phase) = realized_pairings(n, edges, [u%2 for u in range(n)], [f, g])
    forced = set()
    for (u, v), current in zip(native, row):
        if (phase[u]+phase[v]) % 5:
            forced.add(u if current != phase[u] else v)
    assert len(forced) == 4
    options = []
    for scale in (1, 2):
        lifted = [ODD[x*scale % 5] for x in row]
        winding = divergence(n+2, native, lifted)
        assert all(abs(x) == 5 for x in winding)
        signs = [x//5 for x in winding]
        mono = [(u, v) for u, v in native if signs[u] == signs[v]]
        assert all(u in forced or v in forced for u,v in mono)
        options.append((len(mono), signs))
    assert sum(x[0] for x in options) == 4
    count, signs = min(options)
    assert count == 2
    native_adj = [set() for _ in range(n+2)]
    for u, v in native:
        native_adj[u].add(v)
        native_adj[v].add(u)
    remote = distances(native_adj, forced)
    candidates = sorted((i for i, endpoints in enumerate(native) if min(remote[v] for v in endpoints) >= 4),
                        key=lambda i: min(native[i]))
    marks = greedy_marks(native, [], 6, candidates)
    nonbip = all_signs(n+2, native, signs, marks, pairings(marks))
    assert nonbip == 120
    return matched, three, six, nonbip


if __name__ == '__main__':
    matched, three, six, nonbip = check()
    print(f"Three clustered joins: {three} physical rows, {matched} fixed-phase matching rows.")
    print(f"Six clustered joins: {six} physical rows. Nonbipartite three-join section: {nonbip} rows.")
    print(f"Prism with five incident marks: all {arbitrary_divergences()} balanced divergence words.")
