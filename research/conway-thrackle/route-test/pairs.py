"""A stronger necessary test using non-neighbor intersections as well.
No successful walk in this search is a certificate of a drawing.
"""
import argparse
from collections import deque, Counter
from time import monotonic
from routes import Map, Route, pair_cores, test_core


def test(base, n, stats, trace=False, minimum=6):
    j = n + 2
    full = (1 << j)-1
    lastmask = full ^ (1 << (n+1))
    starts = set(base.routes(full ^ (1 << n), n))
    if not starts:
        return None
    reports = {}
    compat = {}
    labels = {}

    def name(r):
        if r not in labels:
            labels[r] = len(labels)
        return labels[r]

    def piece(r):
        return base.draw(r, n if r.first else n+2, n+3, j)

    def normal(route, parent):
        return Route(None, tuple(parent[x] for x in route.sides if x[2] != j),
                     parent[route.last] if route.last else None)

    def options(r):
        if r not in reports:
            panel, parent = piece(r)
            more = {normal(z, parent) for z in panel.routes(full, n+3)}
            ends = {normal(z, parent) for z in panel.routes(lastmask, n+3, n+1)}
            reports[r] = more, ends
            stats["visited"] += 1
            stats["next"] += len(more)
            stats["finish"] += len(ends)
        return reports[r]

    def compatible(r):
        if r not in compat:
            panel, parent = piece(r)
            more = {normal(z, parent) for z in panel.routes(full | (1 << j), None)}
            ends = {normal(z, parent) for z in panel.routes(lastmask | (1 << j), None, n+1)}
            compat[r] = frozenset(more | ends)
            stats["tests"] += 1
            stats["accepted"] += len(compat[r])
        return compat[r]

    # A state remembers the latest edge, the number of edges in a
    # putative cycle if we went directly to the last edge and a set
    # of possible later routes compatible with all earlier edges.
    seen = {}
    todo = deque((r, 4, None, (r,)) for r in starts)
    while todo:
        r, length, allowed, witness = todo.popleft()
        key = (r, length)
        if allowed is not None:
            frontier = seen.setdefault(key, [])
            if any(allowed <= old for old in frontier):
                continue
            frontier[:] = [old for old in frontier if not old <= allowed]
            frontier.append(allowed)
        stats["expanded"] += 1
        more, ends = options(r)
        if allowed is not None:
            more, ends = more & allowed, ends & allowed
        if length == minimum and ends:
            seq = witness+(next(iter(ends)),)
            stats["pair_live"] += 1
            stats["min"+str(len(seq)+2)] += 1
            if trace:
                print("survivor", len(seq)+2, [name(z) for z in seq])
                for z in seq:
                    print(name(z), z)
            return seq
        if not more:
            continue
        future = compatible(r)
        if allowed is not None:
            future = future & allowed
        if not future:
            continue
        newlength = length+1 if length < minimum+1 else minimum
        for z in more:
            todo.append((z, newlength, future, witness+(z,)))
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--cycle", type=int, default=6)
    parser.add_argument("--limit", type=int, default=16)
    parser.add_argument("--minimum", type=int, default=6)
    parser.add_argument("--trace", action="store_true")
    parser.add_argument("--all-cores", action="store_true")
    parser.add_argument("--skip", type=int, default=0)
    parser.add_argument("--control", action="store_true")
    args = parser.parse_args()
    assert args.minimum % 2 == 0 and args.minimum >= 6
    n = args.cycle
    stats = Counter()
    start = monotonic()
    if args.control:
        path = Map([[(0, 10, 0), (10, 1, 1), (1, 10, 1), (10, 0, 0)]])
        assert test(path, 0, Counter(), minimum=6)
        print("path control survived", flush=True)
    for i, g in enumerate(pair_cores(n, stats, False)):
        if i < args.skip:
            continue
        if i < args.skip + args.limit:
            if test_core(g, n, stats):
                hit = test(g, n, stats, args.trace, args.minimum)
                if hit and args.trace:
                    print("core", i, g.faces, flush=True)
                    break
            if i < 4 or (i+1) % 30 == 0:
                print("at", i+1, dict(stats), round(monotonic()-start,3), flush=True)
        if i+1 >= args.skip + args.limit and not args.all_cores:
            print("stopped at cap", flush=True)
            break
    print("final", dict(stats), round(monotonic()-start,3), flush=True)


if __name__ == "__main__":
    main()
