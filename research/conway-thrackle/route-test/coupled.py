"""Necessary route compatibility for two arbitrarily long paths at once."""
import argparse
from collections import Counter, deque
from time import monotonic
from routes import Map, Route, opposite
from window import reduce_to_base


def arms(length, counts, audit=False):
    """The arm vertices are named by their unique incoming edge label."""
    center = 4*length+100
    star = Map([[d for i in range(4) for d in ((center, i, i), (i, center, i))]])
    def add(panel, i):
        if audit:
            panel.audit()
        counts["arms"+str(i)] += 1
        if i == 4*length:
            yield panel
        else:
            for new in panel.attach(i-4, i, i, (i-4,)):
                yield from add(new, i+1)
    yield from add(star, 4)


def reverse(r):
    return Route(r.last, tuple(map(opposite, reversed(r.sides))), r.first)


class Coupled:
    def __init__(self, base, j, stats, minimum):
        self.base = base
        self.j = j
        self.stats = stats
        self.minimum = minimum
        self.first = [j-4, j-2]
        self.last = [j-3, j-1]
        self.full = (1 << j)-1
        self.starts = [frozenset(base.routes(self.full ^ (1 << p), p))
                       for p in self.first]
        self.options = {}
        self.compat = {}
        self.single_result = {}

    def piece(self, r):
        return self.base.draw(r, r.first[0] if r.first else self.j,
                              r.last[0] if r.last else self.j+1, self.j)

    def next(self, r, group):
        if (r, group) not in self.options:
            assert not r.last
            old, parent = self.piece(r)
            q = self.last[group]
            endings = frozenset(reduce_to_base(p, parent)
                    for p in old.routes(self.full ^ (1 << q), self.j+1, q))
            more = frozenset(reduce_to_base(p, parent)
                    for p in old.routes(self.full, self.j+1))
            self.options[r, group] = more, endings
            self.stats["transitions"] += len(more) + len(endings)
            self.stats["states"] += 1
        return self.options[r, group]

    def compatible(self, r):
        if r not in self.compat:
            old, parent = self.piece(r)
            wanted = (1 << (self.j+1))-1
            allow = {reduce_to_base(p, parent) for p in old.routes(wanted, None)}
            for q in self.first + self.last:
                if (r.first and r.first[0] == q) or (r.last and r.last[0] == q):
                    continue
                for p in old.routes(wanted ^ (1 << q), None, q):
                    normal = reduce_to_base(p, parent)
                    allow.add(reverse(normal) if q in self.first else normal)
            self.compat[r] = frozenset(allow)
            self.stats["tests"] += 1
            self.stats["compatible"] += len(allow)
        return self.compat[r]

    def single(self, group, permit=None, pairs=False):
        key = group, permit, pairs
        if key in self.single_result:
            return self.single_result[key]
        starts = self.starts[group]
        if permit is not None:
            starts = starts & permit
        work = deque((r, 2, permit, (r,)) for r in starts)
        seen = {}
        while work:
            r, length, allowed, chain = work.popleft()
            frontier = seen.setdefault((r, length), [])
            if any(a is None or (allowed is not None and allowed <= a) for a in frontier):
                continue
            frontier[:] = [a for a in frontier if allowed is not None and not a <= allowed]
            frontier.append(allowed)
            self.stats["single"] += 1
            more, ends = self.next(r, group)
            if allowed is not None:
                more, ends = more & allowed, ends & allowed
            if length == self.minimum and ends:
                self.single_result[key] = chain + (next(iter(ends)),)
                return self.single_result[key]
            if not more:
                continue
            future = allowed
            if pairs:
                future = self.compatible(r)
                if allowed is not None:
                    future = future & allowed
                if not future:
                    continue
            count = length+1 if length <= self.minimum else self.minimum
            for s in more:
                work.append((s, count, future, chain+(s,)))
        self.single_result[key] = None
        return None

    def simultaneous(self, trace=False):
        # Search A with a set of allowed B vertices. Every A vertex
        # restricts B immediately. It restricts A from two steps later.
        for group in (0,1):
            if not self.single(group):
                return
            self.stats["single"+str(group)] += 1
        for group in (0,1):
            if not self.single(group, pairs=True):
                return
            self.stats["pair"+str(group)] += 1
        if len(self.starts[0]) <= len(self.starts[1]):
            a, b = 0, 1
        else:
            a, b = 1, 0
        work = deque((r, 2, None, None, (r,)) for r in self.starts[a])
        seen = {}
        while work:
            r, length, allowed, other, chain = work.popleft()
            self.stats["joint"] += 1
            compatible = self.compatible(r)
            other = other & compatible if other is not None else compatible
            if not self.single(b, other):
                continue
            if allowed is not None:
                frontier = seen.setdefault((r, length), [])
                if any(allowed <= left and other <= right for left, right in frontier):
                    continue
                frontier[:] = [(left,right) for left,right in frontier
                               if not (left <= allowed and right <= other)]
                frontier.append((allowed, other))
            more, ends = self.next(r, a)
            if allowed is not None:
                more, ends = more & allowed, ends & allowed
            if length == self.minimum:
                for last in ends:
                    other_path = self.single(b, other & self.compatible(last), True)
                    if other_path:
                        self.stats["coupled"] += 1
                        self.stats["at"+str(len(chain)+1)+"+"+str(len(other_path))] += 1
                        if trace:
                            print("surviving pair", a, chain+(last,), other_path, flush=True)
                        return chain+(last,), other_path
            future = compatible & allowed if allowed is not None else compatible
            if not future:
                continue
            count = length+1 if length <= self.minimum else self.minimum
            for s in more:
                work.append((s, count, future, other, chain+(s,)))
        return None


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--arms", type=int, default=2)
    p.add_argument("--minimum", type=int, default=6)
    p.add_argument("--trace", action="store_true")
    p.add_argument("--audit", action="store_true")
    p.add_argument("--limit", type=int, default=100)
    p.add_argument("--skip", type=int, default=0)
    args = p.parse_args()
    assert args.arms >= 1 and args.minimum % 2 == 0
    threshold = args.minimum - 2*args.arms
    assert threshold >= 2
    start = monotonic()
    stats = Counter()
    print("begin", args, flush=True)
    for i, base in enumerate(arms(args.arms, stats, args.audit)):
        if i < args.skip:
            continue
        if i >= args.skip + args.limit:
            print("incomplete, cap reached", flush=True)
            break
        model = Coupled(base, args.arms*4, stats, threshold)
        result = model.simultaneous(args.trace)
        if i < 5 or (i+1)%100 == 0:
            print(i+1, dict(stats), round(monotonic()-start,3), flush=True)
        if args.trace and result:
            print("example", i, base.faces, flush=True)
            break
    else:
        print("completed", flush=True)
    print("end", dict(stats), round(monotonic()-start,3), flush=True)


if __name__ == "__main__":
    main()
