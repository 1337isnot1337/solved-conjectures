"""Exploratory face traversal search for two thrackled cycles.
A dart (u,v,i) is the side of an original edge i between consecutive
vertices of its planarization. Each face lists its oriented sides in order.
Negative vertices are crossings. Positive vertices and zero are graph vertices.
"""
from collections import Counter, deque
from time import monotonic
from argparse import ArgumentParser
from dataclasses import dataclass


def opposite(dart):
    u, v, label = dart
    return v, u, label


def crossing(i, j):
    assert 0 <= i < j
    return -(1 + (j * (j - 1)) // 2 + i)


@dataclass(frozen=True)
class Route:
    first: object  # dart following the starting corner, or None for a free end
    sides: tuple   # each encountered side on the current face
    last: object   # dart following the target corner, or None for a free end


def fits(a, b, earlier):
    if a < 0 or b < 0:
        return True
    lo, hi = min(a, b), max(a, b)
    return all((lo < c < hi) == (lo < d < hi) for c, d in earlier)


class Map:
    def __init__(self, faces):
        self.faces = tuple(tuple(f) for f in faces)
        self.place = {d: (i, 2*j+1) for i, f in enumerate(self.faces)
                      for j, d in enumerate(f)}
        self.moves = [[(1 << d[2], d, 2*j+1, *self.place[opposite(d)])
                       for j, d in enumerate(f)] for f in self.faces]

    def audit(self):
        assert sum(map(len, self.faces)) == len(self.place)
        assert len({d[0] for d in self.place}) - len(self.place)//2 + len(self.faces) == 2
        for f in self.faces:
            assert all(f[i-1][1] == d[0] for i, d in enumerate(f))
            for i, d in enumerate(f):
                if d[0] < 0:
                    assert d[2] != f[i-1][2]
        for v in {d[0] for d in self.place}:
            darts = {d for d in self.place if d[0] == v}
            first = d = next(iter(darts))
            while d in darts:
                darts.remove(d)
                f, p = self.place[opposite(d)]
                d = self.faces[f][((p+1)//2) % len(self.faces[f])]
            assert d == first and not darts
        return self

    def routes(self, wanted, start, end=None):
        # Boundary sides have odd positions. Corners have even positions.
        earlier = [[] for _ in self.faces]
        path = []
        if start is None:
            roots = [(f, -1, None) for f in range(len(self.faces))]
        else:
            roots = [(f, p-1, d) for d, (f, p) in self.place.items() if d[0] == start]

        def search(f, p, todo):
            old = earlier[f]
            if not todo:
                if end is None:
                    yield Route(first, tuple(path), None)
                else:
                    for i, d in enumerate(self.faces[f]):
                        if d[0] == end and fits(p, 2*i, old):
                            yield Route(first, tuple(path), d)
                return
            for bit, d, pos, g, q in self.moves[f]:
                if todo & bit and fits(p, pos, old):
                    path.append(d)
                    if p >= 0:
                        old.append((p, pos))
                    yield from search(g, q, todo ^ bit)
                    if p >= 0:
                        old.pop()
                    path.pop()

        for f, p, first in roots:
            yield from search(f, p, wanted)

    def draw(self, route, a, b, j):
        # Mark each contact on *both* banks. The two marks are distinct.
        hit = {}
        for d in route.sides:
            hit[d] = hit[opposite(d)] = crossing(d[2], j)
        splits = {}
        parent = {}
        for d in self.place:
            u, v, i = d
            pieces = ((u, hit[d], i), (hit[d], v, i)) if d in hit else (d,)
            splits[d] = pieces
            for y in pieces:
                parent[y] = d
        faces = [[piece for d in f for piece in splits[d]] for f in self.faces]
        source = splits[route.first][0] if route.first is not None else None
        target = splits[route.last][0] if route.last is not None else None
        exits = [source] + [splits[opposite(d)][1] for d in route.sides]
        entries = [splits[d][1] for d in route.sides] + [target]
        for s, t in zip(exits, entries):
            assert s is not None or t is not None
            v = s[0] if s is not None else a
            w = t[0] if t is not None else b
            marker = s if s is not None else t
            ix = next(i for i, f in enumerate(faces) if marker in f)
            f = faces.pop(ix)
            z = f.index(marker)
            f = f[z:] + f[:z]
            d = (v, w, j)
            if s is None:
                faces.append([opposite(d), d] + f)
            elif t is None:
                faces.append([d, opposite(d)] + f)
            else:
                pos = f.index(t)
                faces.append(f[:pos] + [opposite(d)])
                faces.append(f[pos:] + [d])
        return Map(faces), parent

    def attach(self, a, b, j, skip, close=False):
        wanted = ((1 << j)-1) ^ sum(1 << i for i in skip)
        for route in self.routes(wanted, a, b if close else None):
            g, _ = self.draw(route, a, b, j)
            yield g


def cycle(n):
    def prefix(edges):
        if edges == 1:
            yield Map([[(0, 1, 0), (1, 0, 0)]])
        elif edges == n:
            for g in prefix(n-1):
                yield from g.attach(n-1, 0, n-1, (0, n-2), close=True)
        else:
            for g in prefix(edges-1):
                yield from g.attach(edges-1, edges, edges-1, (edges-2,))
    yield from prefix(n)


def pair_cores(n, counts, audit=True):
    for base in cycle(n):
        counts["cycles"] += 1
        if audit:
            base.audit()
        for left in base.attach(0, n, n, (0, n-1)):
            counts["arms"] += 1
            for both in left.attach(0, n+1, n+1, (0, n-1, n)):
                counts["co"] += 1
                if audit:
                    both.audit()
                yield both


def test_core(base, n, stats, audit=False):
    """Forget all earlier edges except the most recent one.
    Every true completion survives. A surviving walk need not be drawable.
    """
    j = n+2
    full = (1 << j)-1
    starts = list(base.routes(full ^ (1 << n), n))
    stats["starts"] += len(starts)
    pending = deque((r, 0) for r in starts)
    seen = set(pending)
    moves = {}
    while pending:
        r, count = pending.popleft()
        if r not in moves:
            panel, parent = base.draw(r, n if r.first else n+2, n+3, j)
            if audit:
                panel.audit()
            # The free tip is n+3. Edges out of it skip j.
            last = any(panel.routes(full ^ (1 << (n+1)), n+3, n+1))
            nxt = {Route(None, tuple(parent[d] for d in p.sides), None)
                   for p in panel.routes(full, n+3)}
            moves[r] = last, nxt
            stats["states"] += 1
            stats["moves"] += len(nxt)
        last, nxt = moves[r]
        # count is zero on the first edge and otherwise counts
        # internal full transversals before the final edge, modulo
        # parity with a separate value for zero.
        if count == 2 and last:
            stats["live"] += 1
            return True
        for z in nxt:
            item = (z, 1 if count != 1 else 2)
            if item not in seen:
                seen.add(item)
                pending.append(item)
    return False


def main():
    parser = ArgumentParser()
    parser.add_argument("--cycle", type=int, default=6)
    parser.add_argument("--limit", type=int, default=32)
    parser.add_argument("--audit", action="store_true")
    parser.add_argument("--all-cores", action="store_true")
    args = parser.parse_args()
    start = monotonic()
    n = args.cycle
    assert n >= 3
    print("cycle", n, "cap", args.limit, flush=True)
    counts = Counter()
    for i, g in enumerate(pair_cores(n, counts, args.audit)):
        if i < args.limit:
            test_core(g, n, counts, args.audit)
            if i < 4 or (i+1) % 50 == 0:
                print(i+1, dict(counts), round(monotonic()-start,3), flush=True)
        if not args.all_cores and i+1 >= args.limit:
            print("stopped at cap", flush=True)
            break
    print("total", dict(counts), round(monotonic()-start,3), flush=True)


if __name__ == "__main__":
    main()
