"""Keep an exact drawing of the most recent k edges of a growing path."""
import argparse
from collections import Counter, deque, defaultdict
from time import monotonic
from routes import Map, Route, opposite, crossing, pair_cores, test_core
from pairs import test as pairs_test


def normal_faces(panel):
    def sorted_face(face):
        i = face.index(min(face))
        return face[i:] + face[:i]
    return tuple(sorted(sorted_face(f) for f in panel.faces))


def erase(panel, j, k):
    """Forget original edge j in a map on labels 0..j+k-1.
    There are k stored path edges, with j the oldest of them.
    Glue the opposite banks of all segments of j and then smooth
    degree-two crossings of surviving edges with j.
    """
    def relabel(i):
        return i-1 if i > j else i
    # The first shared tip j+1 becomes free tip j.
    renamed = {v: v-1 for v in range(j+1, j+k+1)}
    for b in range(j+1, j+k):
        for a in range(b):
            if a != j:
                renamed[crossing(a,b)] = crossing(relabel(a), relabel(b))

    gone = {d[0] for d in panel.place if d[2] == j and d[0] < 0}
    successor = {f[i-1]: d for f in panel.faces for i, d in enumerate(f)}

    def skip(d):
        d = successor[d]
        while d[2] == j:
            d = successor[opposite(d)]
        return d

    starts = {d for d in panel.place if d[2] != j and d[0] not in gone}
    out = []
    while starts:
        first = d = next(iter(starts))
        cycle = []
        while True:
            starts.remove(d)
            v, _, i = d
            while d[1] in gone:
                d = skip(d)
                assert d[2] == i
            w = d[1]
            cycle.append((renamed.get(v,v), renamed.get(w,w), relabel(i)))
            d = skip(d)
            if d == first:
                break
        out.append(cycle)
    return Map(out)


def projection(base, panel, j):
    """Map the subdivided sides of base back to its sides."""
    old = {d[0] for d in base.place}
    by_vertex = defaultdict(list)
    for d in panel.place:
        if d[2] < j:
            by_vertex[d[0], d[2]].append(d)
    result = {}
    for (v, label), darts in by_vertex.items():
        if v not in old:
            continue
        for d in darts:
            chain = [d]
            while d[1] not in old:
                a, b = by_vertex[d[1], label]
                d = b if a == opposite(d) else a
                chain.append(d)
            root = (v, d[1], label)
            assert root in base.place
            for y in chain:
                result[y] = root
    return result


def reduce_to_base(p, proj):
    return Route(None, tuple(proj[d] for d in p.sides if d in proj),
                 proj[p.last] if p.last is not None else None)


def test(base, n, stats, memory=2, minimum=6, audit=False, pairs=True, trace=False):
    j = n + 2
    full = (1 << j)-1
    workspace = deque()
    for r in base.routes(full ^ (1 << n), n):
        panel, _ = base.draw(r, n, j+1, j)
        workspace.append((panel, 1, 4, None, (r,)))
    seen = {}
    compat = {}

    def compatible(r):
        if r not in compat:
            panel, parent = base.draw(r, n if r.first else j, j+1, j)
            complete = full | (1 << j)
            more = {reduce_to_base(p, parent) for p in panel.routes(complete, None)}
            ends = {reduce_to_base(p, parent)
                    for p in panel.routes(complete ^ (1 << (n+1)), None, n+1)}
            compat[r] = frozenset(more | ends)
        return compat[r]

    while workspace:
        panel, k, length, allowed, path = workspace.popleft()
        if audit:
            panel.audit()
        key = (normal_faces(panel), length)
        frontier = seen.setdefault(key, [])
        if any(old is None or (allowed is not None and allowed <= old) for old in frontier):
            continue
        frontier[:] = [old for old in frontier if allowed is not None and not old <= allowed]
        frontier.append(allowed)
        stats["windows"] += 1
        t = j+k
        # Cross every edge apart from the most recent one.
        wanted = (1 << (t-1))-1
        proj = projection(base, panel, j)
        if length == minimum:
            for final in panel.routes(wanted ^ (1 << (n+1)), t, n+1):
                last = reduce_to_base(final, proj)
                if allowed is None or last in allowed:
                    stats["survivors"] += 1
                    stats["length"+str(len(path)+3)] += 1
                    if audit:
                        panel.draw(final, t, n+1, t)[0].audit()
                    if trace:
                        print("surviving sequence", path + (last,), flush=True)
                    return path + (last,)
        future = None
        new_length = length+1 if length < minimum+1 else minimum
        for route in panel.routes(wanted, t):
            r = reduce_to_base(route, proj)
            if allowed is not None and r not in allowed:
                continue
            if pairs and future is None:
                future = compatible(path[-1])
                if allowed is not None:
                    future = future & allowed
                if not future:
                    break
            piece, _ = panel.draw(route, t, t+1, t)
            if k == memory:
                if audit:
                    piece.audit()
                piece = erase(piece, j, k+1)
                if audit and k == 1:
                    target, _ = base.draw(r, j, j+1, j)
                    assert normal_faces(target) == normal_faces(piece)
            stats["extensions"] += 1
            workspace.append((piece, min(memory, k+1), new_length, future, path+(r,)))
    return None


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cycle", type=int, default=6)
    p.add_argument("--minimum", type=int, default=6)
    p.add_argument("--memory", type=int, default=2)
    p.add_argument("--limit", type=int, default=64)
    p.add_argument("--skip", type=int, default=0)
    p.add_argument("--trace", action="store_true")
    p.add_argument("--audit", action="store_true")
    p.add_argument("--control", action="store_true")
    p.add_argument("--no-pairs", action="store_true")
    args = p.parse_args()
    assert args.memory >= 1 and args.minimum >= 6 and args.minimum % 2 == 0
    start = monotonic()
    n = args.cycle
    stats = Counter()
    print("start", args, flush=True)
    if args.control:
        path = Map([[(0, 10, 0), (10, 1, 1), (1, 10, 1), (10, 0, 0)]])
        for memory in (1, 2, 3):
            control_stats = Counter()
            assert test(path, 0, control_stats, memory, 6, True)
            print("path control", memory, dict(control_stats), flush=True)
    for i, g in enumerate(pair_cores(n, stats, args.audit)):
        if i < args.skip:
            continue
        if i >= args.skip + args.limit:
            print("incomplete, cap reached", flush=True)
            break
        if test_core(g, n, stats, args.audit):
            if args.no_pairs or pairs_test(g, n, stats, minimum=args.minimum):
                ok = test(g, n, stats, args.memory, args.minimum, args.audit,
                          not args.no_pairs, args.trace)
                if ok and args.trace:
                    print("core", i, g.faces, flush=True)
                    break
        if i < 4 or (i+1) % 50 == 0:
            print(i+1, dict(stats), round(monotonic()-start,3), flush=True)
    else:
        print("completed", flush=True)
    print("final", dict(stats), round(monotonic()-start,3), flush=True)


if __name__ == "__main__":
    main()
