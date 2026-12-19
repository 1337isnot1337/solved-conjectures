"""Exercise the five-hub routing theorem. Python 3, standard library only."""
from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

H = range(3)
A, B = 3, 4


def tables(r, p, q, double):
    """Find both tables directly by enumerating the free entry in the first row."""
    h = r // 2
    for step in (0, 1, -1):
        t = [[0 if i == j else h + (step if (j-i) % 3 == 1 else -step)
              for j in H] for i in H]
        if any(t[i][j] < double[i] for i, j in permutations(H, 2)):
            continue
        for z in range(t[0][1] + 1):
            u = [[0] * 3 for _ in H]
            u[0][1], u[0][2] = z, p[0] - z
            u[1][2] = q[2] - u[0][2]
            u[1][0] = p[1] - u[1][2]
            u[2][0] = q[0] - u[1][0]
            u[2][1] = p[2] - u[2][0]
            if all(0 <= u[i][j] <= t[i][j] for i in H for j in H):
                assert [sum(c) for c in zip(*u)] == q
                v = [[t[i][j]-u[i][j] for j in H] for i in H]
                return step, {A: u, B: v}
    raise AssertionError((r, p, q, double))


def margins(r):
    count = Counter()
    for a, b in product(range(-r, r+1), repeat=2):
        s = [a, b, -a-b]
        if abs(s[2]) > r:
            continue
        for d in product(*[(-1, 1) if x % 2 else (0,) for x in s]):
            p = [(r+d[i]+s[i])//2 for i in H]
            q = [(r+d[i]-s[i])//2 for i in H]
            # Maximal number of double pairs allowed by the label counts.
            double = [(r-abs(x))//2 for x in s]
            step, _ = tables(r, p, q, double)
            count[step] += 1
    return count


def orient(pair, cells, marked):
    """Split marked cells by apex label, temporarily complete odd degrees."""
    def node(x):
        v = x//2
        return cells[v][1], cells[pair[x]//2][0] if v in marked else v+5

    graph = defaultdict(list)
    for x, y in enumerate(pair):
        graph[node(x)].append((node(y), x))
    for i in H:
        if len(graph[i, A]) % 2:
            graph[i, A].append(((i, B), -2-2*i))
            graph[i, B].append(((i, A), -1-2*i))
    used = set()
    for start in graph:
        here = start
        while graph[here]:
            dest, x = graph[here].pop()
            if (pair[x] if x >= 0 else x ^ 1) in used:
                continue
            used.add(x)
            here = dest
        assert here == start
    return used


def trial(r, rng, forced):
    # Cell codes (apex, i) for spokes and (-1, i) for triangle cells.
    cells = [(a, i) for i in H for a in (A, B) for _ in range(2*r)]
    cells += [(-1, i) for i in H for _ in range(r)]
    pair = [-1] * (2 * len(cells))
    spokes = defaultdict(list)
    for x in range(24*r):
        spokes[cells[x//2]].append(x)
    for group in spokes.values():
        rng.shuffle(group)
    labels = [A, B] * (3*r)
    rng.shuffle(labels)
    if forced:
        labels = [A]*(r+1) + [B]*(r-1) + [A]*(2*r-1) + [B] + [B]*(2*r)

    def link(x, y):
        pair[x], pair[y] = y, x

    for x, a in enumerate(labels, 24*r):
        link(x, spokes[a, cells[x//2][1]].pop())
    ends = [[x for i in H for x in spokes[a, i]] for a in (A, B)]
    rng.shuffle(ends[0])
    for x, y in zip(*ends, strict=True):
        link(x, y)
    triangles = range(12*r, 15*r)
    marked = {v for v in triangles if cells[pair[2*v]//2][0] != cells[pair[2*v+1]//2][0]}
    outgoing = orient(pair, cells, marked)

    assign = {}
    for x in range(24*r):
        a, i = cells[x//2]
        assign[x] = a if x in outgoing else i
    single, incoming, leaving = defaultdict(list), defaultdict(list), defaultdict(list)
    p, q = [0]*3, [0]*3
    for v in triangles:
        i = cells[v][1]
        ins = [x for x in (2*v, 2*v+1) if x not in outgoing]
        p[i] += sum(assign[pair[x]] == A for x in ins)
        q[i] += sum(x in outgoing and cells[pair[x]//2][0] == B for x in (2*v, 2*v+1))
        if len(ins) == 1:
            single[i].append(ins[0])
        elif ins:
            incoming[i].append(ins)
        else:
            leaving[i].append(v)
    step, t = tables(r, p, q, [len(incoming[i]) for i in H])
    for i in H:
        j, k = sorted(set(H)-{i})
        for ins, other in zip(incoming[i], leaving[i], strict=True):
            if not (t[A][i][j] and t[B][i][k]):
                j, k = k, j
            for x in ins:
                a = assign[pair[x]]
                dest = j if a == A else k
                assert t[a][i][dest] > 0
                t[a][i][dest] -= 1
                assign[x] = dest
            assign[2*other], assign[2*other+1] = j, k
        for x in single[i]:
            a = assign[pair[x]]
            dest = next(b for b in H if t[a][i][b])
            t[a][i][dest] -= 1
            assign[x], assign[x ^ 1] = dest, 3-i-dest

    # Expand every walk and compare actual edges to the entire simple graph.
    graph, used = set(), set()
    paths = defaultdict(list)
    for v, (a, i) in enumerate(cells):
        x, y = 2*v, 2*v+1
        u, w = assign[x], assign[y]
        assert {u, w} == ({a, i} if a != -1 else set(H)-{i})
        paths[u, w].append((u, y+5, x+5, w))
        graph.add((x+5, y+5))
        graph.update(product((u, w), (x+5, y+5)))
    for x, y in enumerate(pair):
        if x < y:
            u, w = assign[x], assign[y]
            path = paths[u, w].pop() if paths[u, w] else paths[w, u].pop()[::-1]
            walk = (x+5,) + path + (y+5,)
            for a, b in zip(walk, walk[1:]):
                edge = tuple(sorted((a, b)))
                assert edge in graph and edge not in used
                used.add(edge)
    assert len(used) == len(graph) == 75*r
    return step


if __name__ == "__main__":
    counts = sum((margins(r) for r in range(2, 33, 2)), Counter())
    print("Margin vectors by correction", dict(counts), "total", counts.total())
    rng = Random(1655)
    runs = Counter(trial(r, rng, j % 2) for r in (2, 4, 6, 10, 16, 32) for j in range(100))
    print("Expanded pairings by correction", dict(runs), "total", runs.total())
    assert set(runs) == {-1, 0, 1}
