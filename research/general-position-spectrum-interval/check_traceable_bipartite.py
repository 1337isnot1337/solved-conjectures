"""Test the constructive traceable bipartite proof, with a fixed Hamilton order."""
from functools import cache
from itertools import combinations


def check(ok, *data):
    if not ok:
        raise ValueError(data)


@cache
def masks(n):
    return sorted(range(1 << n), key=int.bit_count, reverse=True)


def general_sets(n, arcs):
    """BFS distances, then subsets with no collinear triple, largest first."""
    adj = [[] for _ in range(n)]
    for a, b in arcs:
        adj[a].append(b)
    dist = []
    for a in range(n):
        row = [n] * n
        row[a] = 0
        queue = [a]
        for b in queue:
            for c in adj[b]:
                if row[c] == n:
                    row[c] = row[b] + 1
                    queue.append(c)
        dist.append(row)
    bad = set()
    for a in range(n):
        for c, gap in enumerate(dist[a]):
            if 2 <= gap < n:
                for b in range(n):
                    if b != a and b != c and dist[a][b] + dist[b][c] == gap:
                        bad.add((1 << a) | (1 << b) | (1 << c))
    for m in masks(n):
        if all(m & t != t for t in bad):
            yield {v for v in range(n) if m >> v & 1}


def maximum(n, arcs):
    return next(general_sets(n, arcs))


def sink(arcs, v):
    return [(b, a) if a == v else (a, b) for a, b in arcs]


def verify_five():
    """Test all choices and all possible four-vertex selections in the suffix."""
    cases = 0
    for chords in [set(), {(0, 3)}, {(1, 4)}, {(0, 3), (1, 4)}]:
        edges = {(i, i+1) for i in range(4)} | chords
        sources = {0, 2, 4} if chords else {1, 3}
        initial = [(a, b) if a in sources else (b, a) for a, b in edges]
        check(len(maximum(5, initial)) == 5, chords)
        if not chords:
            choices = [(1, 0), (3, 4)]
        elif len(chords) == 1:
            choices = [(0, 1), (2, 1)] if (0, 3) in chords else [(4, 3), (2, 3)]
        else:
            choices = [(x, y, z) for x in sources for y in (1, 3)
                       for z in sources if x != z]
        for seq in choices:
            arcs = initial
            for i, v in enumerate(seq):
                allowed = {q[i] for q in choices if q[:i] == seq[:i]}
                for selected in general_sets(5, arcs):
                    if len(selected) < 4:
                        break
                    check(allowed & selected, chords, seq, i, selected)
                arcs = sink(arcs, v)
            check(len(maximum(5, arcs)) <= 3, chords, seq)
            cases += 1
    return cases


def construction(n, edges, t):
    # The prefix is a geodesic. The suffix receives every boundary edge.
    length = {2: 0, 3: 1, 4: 3}.get(t, t)
    order = list(range(n))
    if t == 3 and sum(n-1 in e for e in edges) == 1:
        if sum(0 in e for e in edges) > 1:
            order.reverse()
        else:
            order[:-1] = reversed(order[:-1])
    pos = {v: i for i, v in enumerate(order[:-length] if length else order)}
    h = order[n-length:]
    source = set(h[::2])
    moves = []
    if t == 4:
        x, y, z = h
        if not any((a, y) in edges for a in pos):
            source = {y}
        moves = [(y,), (x,)]
    elif t == 5:
        extra = sum(a in h and b in h for a, b in edges)-4
        if extra == 1 and (h[1], h[4]) in edges:
            h.reverse()
        a, b, c, d, e = h
        if extra == 0:
            source = {b, d}
            moves = [(b, d), (a,)]  # second label adjusted after the first move
        elif extra == 1:
            moves = [(a, c), (b,)]
        else:
            moves = [(a, c, e), (b,), (a, c, e)]
    elif t >= 6:
        moves = [(h[0], h[2]), (h[4],), (h[3],)]

    def forward(a, b):
        if a in pos and b in pos:
            return pos[b] == pos[a]+1 or pos[a] > pos[b]+1
        if a in pos or b in pos:
            return a in pos
        return a in source

    arcs = [(a, b) if forward(a, b) else (b, a) for a, b in edges]
    selected = maximum(n, arcs)
    steps = 0
    while len(selected) > t:
        check(steps < len(moves), edges, t, selected)
        options = [v for v in moves[steps] if v in selected]
        check(options, edges, t, steps, selected)
        v = options[0]
        if t == 5 and steps == 0:
            if extra == 0 and v == d:
                moves[1] = (e,)
            if extra == 2:
                moves[2] = tuple(w for w in moves[2] if w != v)
        arcs = sink(arcs, v)
        previous = len(selected)
        selected = maximum(n, arcs)
        check(len(selected) >= previous-1, edges, t, steps, v)
        steps += 1
    check(len(selected) == t, edges, t, selected)
    return steps


if __name__ == "__main__":
    cases = verify_five()
    check(cases == 18, cases)
    print("Five-vertex suffix sequences", cases)
    graphs = targets = moves = 0
    for n in range(2, 10):
        path = {(i, i+1) for i in range(n-1)}
        optional = [(a, b) for a, b in combinations(range(n), 2)
                    if (b-a) % 2 and (a, b) not in path]
        for bits in range(1 << len(optional)):
            edges = path | {e for i, e in enumerate(optional) if bits >> i & 1}
            graphs += 1
            for t in range(2, n+1):
                targets += 1
                moves += construction(n, edges, t)
    check((graphs, targets, moves) == (4696, 36841, 6723), graphs, targets, moves)
    print("Ordered graphs, target scores, sink moves", graphs, targets, moves)
