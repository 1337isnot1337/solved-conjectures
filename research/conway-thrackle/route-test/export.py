"""Serialize canonical drawings and undo symmetries during result checking."""
import argparse
from collections import Counter
from itertools import product
from time import monotonic
from routes import Map, crossing, opposite, pair_cores
from window import normal_faces
from faces import face_test


def emit(panel, i, j, p, q):
    names = {}
    for d in panel.place:
        if d not in names:
            names[d] = len(names)
            names[opposite(d)] = len(names)
    def dart(vertex):
        (x,) = [names[d] for d in panel.place if d[0] == vertex]
        return x
    line = [i, j, dart(p), dart(q), len(panel.faces)]
    for f in panel.faces:
        line.append(len(f))
        for d in f:
            line.extend((names[d], d[2]))
    print(*line)


def touching(panel, n):
    first = d = next(d for d in panel.place if d[0] == 0 and d[2] == n)
    sequence = []
    for _ in range(4):
        sequence.append(d[2])
        f, z = panel.place[opposite(d)]
        d = panel.faces[f][((z+1)//2) % len(panel.faces[f])]
    assert d == first and set(sequence) == {n, n+1, 0, n-1}
    return sequence[2] != n+1


def orbit(panel, n):
    for flip, swap in product(range(2), repeat=2):
        labels = list(range(n))
        points = list(range(n))
        if flip:
            labels.reverse()
            points[1:] = reversed(points[1:])
        leaves = [n+swap, n+1-swap]
        labels += leaves
        points += leaves
        vertices = dict(enumerate(points))
        for j in range(n+2):
            for i in range(j):
                a, b = sorted((labels[i], labels[j]))
                vertices[crossing(i,j)] = crossing(a,b)
        def encode(d):
            a, b, i = d
            return vertices[a], vertices[b], labels[i]
        fs = [tuple(map(encode, f)) for f in panel.faces]
        for opposite_orientation in range(2):
            def rotate(f):
                if opposite_orientation:
                    f = tuple(map(opposite, reversed(f)))
                cut = f.index(min(f))
                return f[cut:] + f[:cut]
            yield tuple(sorted(map(rotate, fs)))


def main():
    import sys
    p = argparse.ArgumentParser()
    p.add_argument("--cycle", type=int, default=6)
    p.add_argument("--limit", type=int)
    p.add_argument("--test", action="store_true")
    p.add_argument("--tips", action="store_true")
    p.add_argument("--none", action="store_true")
    p.add_argument("--audit", action="store_true")
    p.add_argument("--control", action="store_true")
    p.add_argument("--skip", type=int, default=0)
    args = p.parse_args()
    if args.control:
        path = Map([[(0, 10, 0), (10, 1, 1), (1, 10, 1), (10, 0, 0)]])
        emit(path, -1, 2, 0,1)
    start = monotonic()
    n = args.cycle
    reps = set()
    stats = Counter()
    for i,g in enumerate(pair_cores(n,stats,args.audit)):
        if i < args.skip:
            continue
        if args.limit and i >= args.skip + args.limit:
            print("capped",file=sys.stderr)
            break
        if not args.none:
            if n%2==0 and not touching(g,n):
                stats["alternating"] += 1
                continue
            key = normal_faces(g)
            if key in reps:
                stats["duplicate"] += 1
                continue
            reps.update(orbit(g,n))
            stats["representatives"] += 1
        if args.tips or args.test:
            if not face_test(g,n,stats,only=not args.test):
                continue
        stats["sent"] += 1
        emit(g,i,n+2,n,n+1)
    else:
        print("finished",file=sys.stderr)
    print(dict(stats),round(monotonic()-start,3),file=sys.stderr)


if __name__ == "__main__":
    main()
