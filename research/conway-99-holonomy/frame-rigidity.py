"""Check frame rigidity using PGL(2,13) and the incidence of two shell edges."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from sys import argv

if not __debug__:
    raise RuntimeError("Run the checker with assertions enabled.")
if argv[1:] not in ([], ["--control"]):
    raise SystemExit("Use no arguments or --control.")

Q = 5 if argv[1:] else 13
INF = Q
D = tuple(range(1, INF))
POINTS = tuple(range(Q + 1))
MUL = D[1:]


def image(a, b, c, d, x):
    u, v = (a, c) if x == INF else (a*x + b, c*x + d)
    return u * pow(v, -1, Q) % Q if v % Q else INF


GROUP = {tuple(image(a, b, c, d, x) for x in POINTS)
         for a, b, c, d in product(range(Q), repeat=4) if (a*d - b*c) % Q}
assert len(GROUP) == (Q**3 - Q)
BACK = {g: tuple(g.index(x) for x in POINTS) for g in GROUP}
THREE = {(t, g[0], g[INF], g[t]): g for t in D for g in GROUP}
assert len(THREE) == (Q - 1) * (Q**3 - Q)


def frames(h):
    """Normalize at 0, infinity and 1. Assign the other cycles recursively."""
    m = next(i for i in D if pow(h, i, Q) == 1)
    for k in MUL:
        if next(i for i in D if pow(k, i, Q) == 1) != m:
            continue
        f = [0] + [None]*(Q - 1) + [INF]

        def fill(todo, free):
            if not todo:
                yield tuple(f)
                return
            x = min(todo)
            orbit = [x*pow(h, i, Q) % Q for i in range(m)]
            for y in ([1] if x == 1 else sorted(free)):
                target = [y*pow(k, i, Q) % Q for i in range(m)]
                for a, b in zip(orbit, target):
                    f[a] = b
                yield from fill(todo.difference(orbit), free.difference(target))

        for perm in fill(set(D), set(D)):
            if perm != POINTS:
                yield m, k, perm


def mate_returns():
    out = defaultdict(set)
    for g in GROUP - {POINTS}:
        for a, b in permutations([x for x in D if g[x] == x], 2):
            for h in MUL:
                if (g[0] == INF) != (h*a % Q == b):
                    continue
                if (g[INF] == 0) != (h*b % Q == a):
                    continue
                out[h, a, b].add((g[0], g[INF], BACK[g][0], BACK[g][INF]))
    return out


RETURNS = mate_returns()


def matching_list(h, k, f):
    options = {a: set() for a in D}
    for a, b in combinations(D, 2):
        if any(tuple(f[v] for v in row) in RETURNS[k, f[a], f[b]]
               for row in RETURNS[h, a, b]):
            options[a].add(b)
            options[b].add(a)
    if any(len(v) < 2 for v in options.values()):
        return []  # two successive matchings must be disjoint
    row = [0]*Q

    def extend(left):
        if not left:
            yield tuple(row)
            return
        a = min(left)
        for b in sorted(left & options[a]):
            row[a], row[b] = b, a
            yield from extend(left - {a, b})

    return list(extend(set(D)))


def cross_maps(h, f, t, possible):
    """Allowed X_t to Y_t maps indexed by the two mates and one Z test."""
    prev = t*pow(h, -1, Q) % Q
    maps = defaultdict(list)
    for g in GROUP:
        back = BACK[g]
        if g[0] not in D or g[0] == t or back[INF] not in D or back[INF] == t:
            continue
        if g[t] == t:
            continue
        other = THREE[f[t], f[g[0]], f[g[INF]], f[g[t]]]
        if any(BACK[other][f[z]] != f[back[z]] for z in (0, INF, t)):
            continue
        for a in possible:
            b = g[a]
            if b == a or b not in possible or other[f[a]] != f[b]:
                continue
            if (g[t] == 0) != (a == h*t % Q):
                continue
            if (g[INF] == t) != (b == prev):
                continue
            maps[a, b, g[INF] == 0].append(g)
    return maps


def shells(h, f, rows):
    ih = pow(h, -1, Q)
    shift = {p: tuple(ih * p[h*t % Q] % Q for t in range(Q)) for p in rows}
    assert set(shift.values()) == set(rows)
    # Across the last edge the first matching is in the shifted chart.
    maps = {t: cross_maps(h, f, t, {p[t] for p in rows}) for t in D}
    pairs = {t: {(a, b) for a, b, _ in maps[t]} for t in D}
    if any(not v for v in pairs.values()):
        return
    follow = {x: {y for y in rows if all((x[t], y[t]) in pairs[t] for t in D)}
              for x in rows}
    for x in rows:
        for y in follow[x]:
            for z in follow[y]:
                if shift[x] not in follow[z]:
                    continue
                p = (x, y, z, shift[x], shift[y])
                opts = {(i, t): maps[t].get((p[i][t], p[i+1][t], p[i+2][t] == ih*t % Q))
                        for i in range(3) for t in D}
                if all(opts.values()):
                    yield p, opts


def conflict(h, p, opts):
    def site(i, t):
        return i % 3, t * pow(h, i//3, Q) % Q

    graph = {site(i, t): {site(i, p[i][t]), site(i-1, t), site(i+1, t)}
             for i in range(3) for t in D}

    def capacity(x, y):
        return 2 - (y in graph[x]) - (x[0] == y[0]) - len(graph[x] & graph[y])

    def invalid(s):
        return (max(Counter(x[0] for x in s).values()) > 2
                or any(capacity(a, b) <= 0 for a, b in combinations(s, 2)))

    def requirements(i, t, g):
        x, y = site(i, t), site(i+1, t)
        yield {x, y, site(i, BACK[g][INF]), site(i+1, g[0])}
        for u, j in [(site(i, p[i][t]), g[t]), (site(i-1, t), g[INF])]:
            if j in D and j not in (t, p[i+1][t]):
                yield {u, y, site(i+1, j)}

    def compatible(first, second):
        for a, b in product(first, second):
            if any(capacity(u, v) == 1 for u, v in combinations(a & b, 2)):
                if invalid(a | b):
                    return False
        return True

    choices = {}
    for edge, gs in opts.items():
        demands = [list(requirements(*edge, g)) for g in gs]
        choices[edge] = [d for d in demands if not any(map(invalid, d))]
    return any(all(any(other != edge and not any(compatible(d, e) for e in es)
                       for other, es in choices.items()) for d in ds)
               for edge, ds in choices.items())


def check():
    counts = defaultdict(Counter)
    for h in MUL:
        for m, k, f in frames(h):
            c = counts[m]
            c['frame'] += 1
            rows = matching_list(h, k, f)
            if not any(all(x[t] != y[t] for t in D) for x, y in combinations(rows, 2)):
                continue
            c['pair'] += 1
            used = False
            for p, opts in shells(h, f, rows):
                used = True
                c['triple'] += 1
                assert conflict(h, p, opts), (h, k, f, p)
            c['live'] += int(used)
    for m in sorted(counts):
        print(m, *(counts[m][key] for key in ('frame', 'pair', 'live', 'triple')))


def arc_control():
    """Check the true rooted maps on all normalized triangles of the K5 arc graph."""
    arcs = list(permutations(range(5), 2))
    n = [{j for j, (c, d) in enumerate(arcs) if (a == d) != (b == c)}
         for a, b in arcs]

    def transport(a, b):
        c, = n[a] & n[b]
        g = {b: c, c: a}
        for u in n[a] - {b, c}:
            g[u], = (n[u] & n[b]) - {a}
        return g

    def cross(chart, a, b):
        g = transport(a, b)
        return tuple(g[x] for x in chart)

    labels = {0: (5, 7, 8, 12, 16, 6)}
    queue = [0]
    for x in queue:
        for y in n[x]:
            carried = cross(labels[x], x, y)
            if y not in labels:
                labels[y] = carried
                queue.append(y)
            assert tuple(labels[y].index(v) for v in carried) in GROUP
    checked = 0
    for x in queue:
        for y in n[x]:
            z, = n[x] & n[y]
            for d in n[x] - {y, z}:
                # Move 0, infinity and 1 to y, z and d.
                gy = labels[x].index(y)
                gz = labels[x].index(z)
                gd = labels[x].index(d)
                charts = [tuple(labels[x][v] for v in THREE[1, gy, gz, gd])]
                line = [x, y, z, x, y]
                for a, b in zip(line, line[1:]):
                    charts.append(cross(charts[-1], a, b))
                h = charts[0].index(charts[3][1])
                assert h in MUL and all(charts[3][t] == charts[0][h*t % Q] for t in D)
                rows = []
                for a, chart in zip(line, charts):
                    row = [0]
                    for t in D:
                        mate, = n[a] & n[chart[t]]
                        row.append(chart.index(mate))
                    rows.append(tuple(row))
                real = {}
                for i in range(3):
                    for t in D:
                        a, b = charts[i][t], charts[i+1][t]
                        src = cross(charts[i], line[i], a)
                        dst = cross(charts[i+1], line[i+1], b)
                        real[i, t] = tuple(dst.index(v) for v in cross(src, a, b))
                allowed = matching_list(h, h, POINTS)
                assert any(p == tuple(rows) and all(real[e] in opts[e] for e in real)
                           for p, opts in shells(h, POINTS, allowed))
                assert not conflict(h, rows, {e: [g] for e, g in real.items()})
                checked += 1
    assert checked == 480
    print("K5 arc graph. Normalized rootings admitted", checked)


if __name__ == '__main__':
    if Q == 5:
        arc_control()
    else:
        check()
