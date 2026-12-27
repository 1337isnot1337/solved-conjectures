"""Relax the compatibility test to just the sequence of visited tip faces."""
import argparse
from collections import Counter, defaultdict
from time import monotonic
from routes import opposite, pair_cores, Route, Map, cycle


def face_test(panel, n, stats, only=False):
    j = n+2
    full = (1 << j)-1
    def terminal(p):
        return {panel.place[opposite(r.sides[-1])][0]
                for r in panel.routes(full ^ (1 << p), p)}
    left, right = terminal(n), terminal(n+1)
    if not left or not right:
        stats["absent"] += 1
        return False
    stats["both"] += 1
    if left & right:
        stats["together"] += 1
    if only:
        return True
    # Reversing any full transversal gives another such route.
    arcs = defaultdict(set)
    for r in panel.routes(full, None):
        f = panel.place[r.sides[0]][0]
        g = panel.place[opposite(r.sides[-1])][0]
        arcs[f].add(g)
    seen = set()
    nxt = left
    while nxt:
        nxt = {z for x in nxt for y in arcs[x] for z in arcs[y]} - seen
        if not nxt.isdisjoint(right):
            stats["survivor"] += 1
            return True
        seen.update(nxt)
    return False


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--cycle", type=int, default=6)
    p.add_argument("--all", action="store_true")
    p.add_argument("--only", action="store_true")
    p.add_argument("--count", action="store_true")
    p.add_argument("--show", action="store_true")
    p.add_argument("--skip", type=int, default=0)
    p.add_argument("--limit", type=int, default=100)
    args = p.parse_args()
    start = monotonic()
    stats = Counter()
    print("begin", args, flush=True)
    hits = []
    for i, g in enumerate(pair_cores(args.cycle, stats, False)):
        if args.count:
            continue
        if i < args.skip:
            continue
        if i >= args.skip + args.limit and not args.all:
            print("cap reached", flush=True)
            break
        if face_test(g, args.cycle, stats, args.only):
            hits.append(i)
            if len(hits)<=3 and args.show:
                print("example", i, g.faces, flush=True)
        if i < 4 or (i+1)%200==0:
            print(i+1, dict(stats), round(monotonic()-start,3), flush=True)
    else:
        print("complete", flush=True)
    print("final", dict(stats), "hits", hits[:30], round(monotonic()-start,3), flush=True)


if __name__ == "__main__":
    main()
