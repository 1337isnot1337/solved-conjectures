"""Check the pentagon inequality over the integers with the standard library."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations
from pathlib import Path
import sys

HASHES = (
    "9866863f1be4fca741e946afe7580acaaa5748d6ad262c5e9a32667bb6f77774",
    "0db95ca5c357887d44e597c971c983621caba5b5e2c1373eeae72698ba058db1",
    "1707e28830ba223996e4857a60a214f1033737c8f114bee90b82ab8acabedb98",
)


def subsets(xs):
    for size in range(len(xs) + 1):
        yield from combinations(xs, size)


def images(pattern):
    vertices, edges = pattern
    for a in range(5):
        for d in (1, -1):
            p = {v: v[0] + str((d*int(v[1])+a) % 5) for v in vertices}
            yield frozenset(p.values()), frozenset(frozenset(p[x] for x in e) for e in edges)


def representatives():
    # Three mark sets up to dihedral symmetry. A marked a becomes c.
    seen = set()
    rungs = [frozenset((f"a{i}", f"b{i}")) for i in range(5)]
    for marks in ((), (0,), (0, 1)):
        available = {f"a{i}" for i in range(5) if i not in marks}
        available |= {f"b{i}" for i in range(5)
                      if (i+1) % 5 not in marks and (i-1) % 5 not in marks}
        vertices = frozenset(available | {f"c{i}" for i in marks})
        for chosen in subsets([e for e in rungs if e <= available]):
            free = available.difference(*chosen)
            possible = [frozenset((x, y)) for x, y in combinations(free, 2)
                        if x[0] == y[0] and (int(x[1])-int(y[1])) % 5 in (2, 3)]
            for extra in subsets(possible):
                data = vertices, frozenset(chosen + extra)
                if data not in seen:
                    seen.update(images(data))
                    yield data
    assert len(seen) == 1745


def parts(data):
    vertices, edges = data
    for chosen in combinations(vertices, 6):
        h = frozenset(chosen)
        yield h, frozenset(e for e in edges if e <= h)


def support(x):
    offsets = {"a": (0, 1), "b": (2, 4), "c": (0, 1, 3)}
    return frozenset((int(x[1])+j) % 5 for j in offsets[x[0]])


def graph(data):
    vertices, edges = data
    order = sorted(vertices)
    adj = [{(i-1) % 5, (i+1) % 5} for i in range(5)]
    for x in order:
        u = set(support(x))
        for i in u:
            adj[i].add(len(adj))
        adj.append(u)
    for x, y in edges:
        i, j = 5 + order.index(x), 5 + order.index(y)
        adj[i].add(j)
        adj[j].add(i)
    return adj


def multiplicity(pattern):
    adj = graph(pattern)
    symbol = {support(t+str(i)): t+str(i) for i in range(5) for t in "abc"}
    orbit = set(images(pattern))
    count = 0
    for five in combinations(range(11), 5):
        c = set(five)
        if any(len(adj[i] & c) != 2 for i in c):
            continue
        for tail in permutations(five[1:]):
            seq = (five[0],) + tail
            if tail[0] < tail[-1] and all(x in adj[seq[i-1]] for i, x in enumerate(seq)):
                break
        else:
            raise AssertionError("missing cycle order")
        rest = set(range(11)) - c
        names = {x: symbol.get(frozenset(i for i, y in enumerate(seq) if y in adj[x]))
                 for x in rest}
        if None in names.values():
            continue
        edges = frozenset(frozenset((names[x], names[y]))
                          for x, y in combinations(rest, 2) if y in adj[x])
        count += (frozenset(names.values()), edges) in orbit
    return count


def read_cut():
    for line in Path(__file__).with_name("cut.txt").read_text().splitlines():
        idx, c, u, v, w, vs, *es = line.split()
        vertices = frozenset(vs[i:i+2] for i in range(0, len(vs), 2))
        edges = frozenset(frozenset((e[:2], e[2:])) for e in es)
        assert len(vertices) == 6 and all(len(e) == 2 and e <= vertices for e in edges)
        yield int(idx), int(c), (int(u), int(v), int(w)), (vertices, edges)


def survives(data):
    vertices, edges = data
    n = len(vertices)
    m = len(edges)
    if n == 6:
        return m <= 2
    if n == 8:
        return m <= 3
    assert n == 10
    degree = Counter(x for e in edges for x in e)
    if m == 6:
        return len(degree) == 10 and all(degree[x]+degree[y] <= 3 for x, y in edges)
    return m < 5 or (m == 5 and len(degree) >= 8)


def check():
    weights = {}
    totals = [0]*3
    for _, c, counts, key in read_cut():
        assert key not in weights and multiplicity(key) == 1
        for image in images(key):
            weights[image] = c
        for i, n in enumerate(counts):
            totals[i] += c*n
    all_parts, found = set(), set()
    sizes, scores, kept = Counter(), Counter(), Counter()
    for data in representatives():
        a = graph(data)
        for i, j in combinations(range(len(a)), 2):
            cap = 2 - (j in a[i])
            assert len(a[i] & a[j]) <= cap
            if j < 5:
                assert len(a[i] & a[j]) == cap
        sizes[len(data[0])] += 1
        if survives(data):
            kept[len(data[0]), len(data[1])] += 1
        score = 0
        for p in parts(data):
            score += weights.get(p, 0)
            if p not in found:
                found.update(images(p))
                all_parts.add(p)
        assert score >= 0
        scores[score] += 1
    assert sum(kept.values()) == 158 and kept[10, 6] == 4
    assert set(weights) <= found
    assert sizes == {10: 197, 8: 30, 6: 4} and len(all_parts) == 490
    assert (min(scores), max(scores), scores[0]) == (0, 580, 91)
    assert totals == [4348, -4765, -5956]
    print("envelopes", sum(sizes.values()), "patterns", len(all_parts))
    print("remaining at degree 14", sum(kept.values()), "six edges", kept[10, 6])
    print("min/max/tight", min(scores), max(scores), scores[0], "sums", totals)


def counts(path):
    raw = Path(path).read_bytes()
    column = HASHES.index(sha256(raw).hexdigest())
    values = list(map(int, raw.split()))
    assert len(values) == 512601
    for idx, _, expected, _ in read_cut():
        assert expected[column] == values[idx]
    print("checked count column", column + 1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
    for filename in sys.argv[1:]:
        counts(filename)
