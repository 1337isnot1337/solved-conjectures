"""Check marked projections, terminal transitions, and the distribution of path orientations."""

from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb

from verify_one_edge_matching_face import fundamental_cycles


def cycle_space(n, edges):
    words = [0]
    for circuit in fundamental_cycles(n, edges):
        words += [word ^ circuit for word in words]
    return words


@lru_cache(None)
def nowhere_count(n, edges):
    words = cycle_space(n, edges)
    full = (1 << len(edges)) - 1
    return sum((x | y) == full for x in words for y in words)


def contract_unmarked(n, edges, marks):
    group = list(range(n))
    for i, (u, v) in enumerate(edges):
        if not marks >> i & 1 and group[u] != group[v]:
            replace, keep = group[u], group[v]
            group = [keep if old == replace else old for old in group]
    ids = {name: i for i, name in enumerate(sorted(set(group)))}
    reduced = sorted(tuple(sorted((ids[group[u]], ids[group[v]])))
                     for i, (u, v) in enumerate(edges) if marks >> i & 1)
    return len(ids), tuple(reduced)


def verify_every_marked_set(n, edges):
    words = cycle_space(n, edges)
    m = len(edges)
    counts = [0] * (1 << m)
    for x, y in product(words, repeat=2):
        counts[x | y] += 1
    for i in range(m):
        for mask in range(1 << m):
            if not mask >> i & 1:
                counts[mask] += counts[mask | (1 << i)]
    failures = 0
    for mask, count in enumerate(counts):
        k, reduced = contract_unmarked(n, edges, mask)
        unmarked_rank = m - len(reduced) - n + k
        assert count == 4**unmarked_rank * nowhere_count(k, reduced)
        failures += count == 0
    return len(counts), failures


def pairings(legs):
    if not legs:
        yield ()
        return
    first, *rest = legs
    for i, second in enumerate(rest):
        for tail in pairings(rest[:i] + rest[i + 1:]):
            yield ((first, second),) + tail


def verify_terminal_pairings(n, edges):
    incident = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        incident[u].append(i)
        incident[v].append(i)
    odd = [v for v in range(n) if len(incident[v]) % 2]
    interior = [v for v in range(n) if v not in odd]
    ports = [(i, e) for i, v in enumerate(odd) for e in incident[v]]
    split_count = successful = 0
    mark_sets = set()
    for scheme in product(*(pairings(incident[v]) for v in interior)):
        components = list(range(len(edges)))
        for local in scheme:
            for e, f in local:
                a, b = components[e], components[f]
                components = [a if value == b else value for value in components]
        endpoints = defaultdict(list)
        for port in ports:
            endpoints[components[port[1]]].append(port)
        assert all(len(pair) == 2 for pair in endpoints.values())
        pairing = tuple(sorted(tuple(sorted(pair)) for pair in endpoints.values()))
        mark_sets.add(pairing)
        hubs = tuple(sorted(tuple(sorted((left[0], right[0]))) for left, right in pairing))
        # Detached kernels can be disconnected. Test each component separately.
        work = set(range(len(odd)))
        valid = True
        while work:
            sites = {next(iter(work))}
            while True:
                more = {v for edge in hubs if sites.intersection(edge) for v in edge}
                if more <= sites:
                    break
                sites |= more
            ids = {v: i for i, v in enumerate(sorted(sites))}
            part = tuple((ids[u], ids[v]) for u, v in hubs if u in sites)
            valid &= bool(nowhere_count(len(sites), part))
            work -= sites
        successful += valid
        split_count += 1
    assert bool(successful) == bool(nowhere_count(n, tuple(edges)))
    return split_count, len(mark_sets), successful


def check_path_tail_domination():
    checks = 0
    for d in range(1, 51):
        ell = (d - 1) // 5
        for z in range(d + 1):
            for a in range(d - z + 1):
                b = d - z - a
                if max(a, b) > 3 * min(a, b):
                    continue
                def bad(n, outward):
                    return sum(comb(n, i) for i in range(min(n, ell - outward) + 1))
                independent = bad(z, a) + bad(z, b)
                for j in range(z % 2, z + 1, 2):
                    constant = (z - j) // 2
                    grouped = bad(j, a + constant) + bad(j, b + constant)
                    assert grouped << (z - j) <= independent
                    checks += 1
    return checks


def verify_branched_forests(n, edges):
    words = cycle_space(n, edges)
    full = (1 << len(edges)) - 1
    zeros = {full ^ (x | y) for x in words for y in words}
    forests = completions = 0
    for mask in zeros:
        adj = [[] for _ in range(n)]
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                adj[u].append((v, i))
                adj[v].append((u, i))
        if not any(len(row) == 3 for row in adj):
            continue
        assert all(len(row) in (0, 1, 3) for row in adj)
        if any(mask & x == x for x in words if x):
            continue
        seen = set()
        parts = []
        for root in range(n):
            if len(adj[root]) != 1 or root in seen:
                continue
            order = [root]
            seen.add(root)
            for v in order:
                kids = [w for w, _ in adj[v] if w not in seen]
                seen.update(kids)
                order.extend(kids)
                if len(kids) == 2:
                    parts.append((kids[0], v, kids[1]))
                elif len(kids) == 1:
                    assert v == root
                    parts.append((v, kids[0]))
        assert sum(len(path) - 1 for path in parts) == mask.bit_count()
        for signs in product((1, -1), repeat=len(parts)):
            div = [0] * n
            for path, sign in zip(parts, signs):
                div[path[0]] += sign
                div[path[-1]] -= sign
            assert all(abs(div[v]) == 1 for v in range(n) if adj[v])
            completions += 1
        forests += 1
    assert forests
    return forests, completions


if __name__ == "__main__":
    petersen = sorted((min(u, v), max(u, v)) for i in range(5) for u, v in
                      [(i, (i + 1) % 5), (5 + i, 5 + (i + 2) % 5), (i, 5 + i)])
    print("Petersen marked sets and nonprotectable sets:", verify_every_marked_set(10, petersen))
    print("Branched zero forests and their path orientations:", verify_branched_forests(10, petersen))
    print("Exact grouped binomial comparisons through width 50:", check_path_tail_domination())
    marked = ((1 << len(petersen)) - 1) ^ 1
    reduced_order, reduced = contract_unmarked(10, petersen, marked)
    print("One contracted Petersen edge, transitions / pairings / successes:",
          verify_terminal_pairings(reduced_order, reduced))
    # One quartic site has both successful and unsuccessful ways to pair its legs.
    crossing = ((0, 1), (2, 3))
    switched = [edge for edge in petersen if edge not in crossing]
    switched.extend((v, 10) for edge in crossing for v in edge)
    mixed = verify_terminal_pairings(11, switched)
    assert mixed == (3, 3, 2)
    print("Crossed Petersen edges, transitions / pairings / successes:", mixed)
    # Replace one original Petersen site by a K4 containing two spanning trees.
    from_site = iter([0, 10, 11])
    enlarged = [(next(from_site) if u == 0 else u, v) for u, v in petersen]
    block = [0, 10, 11, 12]
    enlarged += [(u, v) for i, u in enumerate(block) for v in block[i + 1:]]
    print("Petersen K4 replacement, transitions / pairings / successes:",
          verify_terminal_pairings(13, enlarged))
