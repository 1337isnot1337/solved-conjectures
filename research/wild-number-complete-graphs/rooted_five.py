"""Check the rooted five-set estimates against direct counts for order 16."""

from collections import Counter, defaultdict
from itertools import combinations

from anchor import EDGES, examples


def local():
    """Check the link packing bound and every nonfull leaf pattern."""
    total = 0
    for c in range(4):
        for u in range(5):
            for b in range(4):
                if 4*c + 3*u + 4*b <= 14:
                    assert 2*c + u + 2*b <= 6
                    total += 1
    for mask in range(15):
        # The bits say which cyclic triples of leaves are supported.
        bits = [(mask >> i) & 1 for i in range(4)]
        transitions = Counter(zip(bits, bits[1:] + bits[:1]))
        B = transitions[1, 0]
        H = transitions[0, 0]
        if sum(bits) <= 2:
            assert 7*B + 3*H + sum(bits) >= 12
        else:
            assert B == 1 and H == 0
    print("Link patterns", total, "nonfull leaf patterns", 15)


def subsystem():
    """A further example with an internal factorization on vertices 0 through 5."""
    outer = range(10)
    table = {}
    for u, v in combinations(range(6), 2):
        table[u, v] = v if u == 0 else 1 + (u+v-2)*3 % 5
    for u, v in combinations(outer, 2):
        if u % 2 == v % 2 or v-u == 5:
            table[u+6, v+6] = 1 + (u+v)*3 % 5
    for i in outer:
        for u, v in ((0, 1), (2, 5)):
            table[tuple(sorted(((i+u) % 10 + 6, (i+v) % 10 + 6)))] = i+6
        for u, v in enumerate((3, 4, 6, 7, 8, 9)):
            table[u, (i+v) % 10 + 6] = i+6
    return [table[e] for e in EDGES]


def switched():
    """Switch the alternating four-cycle 2,4,14,12 in the subsystem."""
    table = dict(zip(EDGES, subsystem(), strict=True))
    for pair in [(2, 4), (4, 14), (12, 14), (2, 12)]:
        assert table[pair] in (3, 6)
        table[pair] = 9 - table[pair]
    return [table[e] for e in EDGES]


def check(colours, root):
    edge = dict(zip(EDGES, colours, strict=True))
    edge.update({(v, u): k for (u, v), k in list(edge.items())})
    for u in range(16):
        assert sorted(edge[u, v] for v in range(16) if u != v) == list(range(1, 16))
    vertices = set(range(16)) - {root}
    name = {edge[root, v]: v for v in vertices}
    mult = Counter(frozenset((u, v, name[edge[u, v]])) for u, v in combinations(vertices, 2))
    d = sum(m == 2 for m in mult.values())
    t = sum(m == 3 for m in mult.values())
    for pair in combinations(vertices, 2):
        assert sum(m for tr, m in mult.items() if set(pair) <= tr) == 3

    rainbow = mix = ordinary = B = H = 0
    records = {}
    for Q in combinations(vertices, 4):
        labels = [edge[e] for e in combinations(Q, 2)]
        rainbow += len(set(labels + [edge[root, v] for v in Q])) == 10
        v = 6 - len(set(labels))
        h = sum(name[k] in Q for k in labels)
        q = sum(frozenset(tr) in mult for tr in combinations(Q, 3))
        records[frozenset(Q)] = (q, v)
        mix += h*v
        ordinary += v
        B += q == 4 and not v
        H += q == 3 and not v
        assert h <= 4 and (h < 3 or v <= 1)
        assert not (h == 4 and v) or (v == 1 and q == 4)
    assert mix == 210 - 2*d - 6*t and ordinary == 315

    groups = defaultdict(set)
    T = 0
    for x in vertices:
        adj = {y: set() for y in vertices if y != x}
        for tr in mult:
            if x in tr:
                y, z = tr - {x}
                adj[y].add(z)
                adj[z].add(y)
        triangle_incidence = 0
        for y, friends in adj.items():
            n = sum(u in adj[v] for u, v in combinations(friends, 2))
            triangle_incidence += n
            if n == 3:
                groups[frozenset(friends | {x, y})].add(x)
        assert triangle_incidence % 3 == 0
        T += triangle_incidence // 3

    counts = Counter(q for q, _ in records.values())
    N, F = counts[2], counts[4]
    assert counts[0] == 420 + 6*d + 15*t - T + F
    assert N == 315 - 6*d - 9*t - 3*T + 6*F
    assert T == counts[3] + 4*F
    C = sum(map(len, groups.values()))
    f = sum(len(cs) == 5 for cs in groups.values())
    g = sum(len(cs) == 2 for cs in groups.values())
    large = [S for S, cs in groups.items() if len(cs) >= 2]
    assert all(len(S & U) <= 1 for S, U in combinations(large, 2))

    pairs, fours = set(), set()
    loss = 0
    for S in large:
        edges = exceptions = 0
        for a, b in combinations(vertices - S, 2):
            choices = [x for x in S if frozenset((x, a, b)) in mult]
            mass = sum(mult[frozenset((x, a, b))] for x in S)
            edges += mass
            loss += mass - len(choices)
            for x, y in combinations(choices, 2):
                Q = frozenset((x, y, a, b))
                if records[Q][0] == 2:
                    assert Q not in pairs
                    pairs.add(Q)
                else:
                    exceptions += 1
        full = len(groups[S]) == 5
        assert edges == (75 if full else 72)
        assert exceptions <= (0 if full else 6)
    assert loss <= 9*d + 18*t
    assert N >= len(pairs) >= 30*f + 21*g - loss

    for S, centres in groups.items():
        assert len(centres) in (1, 2, 5)
        if len(centres) == 5:
            continue
        x = min(centres)
        side = [min(S - {x})]
        for _ in range(3):
            side.append(next(u for u in S - {x} if name[edge[x, u]] == side[-1]))
        assert len(set(side)) == 4 and name[edge[x, side[0]]] == side[-1]
        for _ in range(4):
            a, b, c, e = side
            Q = frozenset((x, a, b, c))
            assert Q not in fours
            fours.add(Q)
            q, v = records[Q]
            assert q == 3 + (frozenset((a, b, c)) in mult)
            assert bool(v) == (frozenset((b, c, e)) in mult)
            side = side[1:] + side[:1]

    assert T - 2*C <= 90
    assert 9*rainbow >= 3*(420 + 18*d + 42*t - 2*T + B) + N
    assert 6*rainbow >= 3*(210 + 11*d + 18*t - T + H + 2*B) + 2*N
    m = 5*f + 2*g
    r = d + 2*t
    leaf_sum = lost = 0
    produced = Counter()
    for S, centres in groups.items():
        for x in centres:
            leaves = S - {x}
            leaf_sum += sum(frozenset(tr) in mult for tr in combinations(leaves, 3))
            for a, b in combinations(leaves, 2):
                for y in vertices - {x, a, b}:
                    multiplicity = mult[frozenset((a, b, y))]
                    if multiplicity:
                        lost += multiplicity - 1
                        if y not in S:
                            Q = frozenset((x, a, b, y))
                            assert records[Q][0] == 2
                            produced[Q] += 1
    assert lost <= 3*r and leaf_sum <= F + 3*m
    assert len(produced) <= N and all(k <= 2 for k in produced.values())
    assert 12*C == sum(produced.values()) + lost + 3*leaf_sum
    assert 7*B + 3*H + F + 11*m >= 12*C
    assert 2*N + 3*r + 3*F + 9*m >= 12*C
    s = N + 9*r - 6*m
    slack = 90 + 2*C - T
    assert s >= 0 and slack >= 0
    assert 27*rainbow >= 3*(1050 + 51*d + 96*t - 5*T + 7*B + 3*H) + 7*N
    assert 9*rainbow >= 615 + 31*d + 57*t + 6*slack + F + m + 2*s
    assert rainbow >= 71
    return rainbow, f, g


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    local()
    for label, colours in [*examples(), ("Six-point subsystem", subsystem()),
                           ("Switched subsystem", switched())]:
        result = [check(colours, z) for z in range(16)]
        counts, full, two = zip(*result)
        print(label, min(counts), max(counts), sorted(set(full)), sorted(set(two)))
