"""Replay the projected square allocation, optionally rebuilding its input from Davis."""
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from runpy import run_path
import sys

TARGET = (2079, 486, 106, 83, 7344, 772, 1179, 14094, 8972, 5263, 4158, 12742, 12036)


def add(out, weight, values):
    for i, v in enumerate(values):
        out[i] += weight * v


def allocation():
    z = [0] * len(TARGET)
    for row in Path(__file__).with_name("allocation.txt").read_text().splitlines():
        n, e, m, q = row.split()
        e, m, q = [list(map(int, a)) for a in (e, m, q)]
        assert int(n) > 0 and len(e) == len(m) == 4 and len(q) == 2
        assert max(e) <= 1
        s = [m[i] + e[i] + e[i-1] for i in range(4)]
        assert all(m[i]+m[i-1]+e[i-1] <= 9 for i in range(4))
        incident = sum(e[i]*(m[i] + m[(i+1) % 4]) for i in range(4))
        add(z, int(n), [1, sum(e), sum(e[i]*e[i-1] for i in range(4)),
                        e[0]*e[2] + e[1]*e[3], sum(m), incident,
                        sum(m)*sum(e)-incident, sum(a*a for a in m),
                        sum(m[i]*m[i-1] for i in range(4)), m[0]*m[2] + m[1]*m[3],
                        sum(q), sum(a*a for a in q), sum(q[i%2]*s[i] for i in range(4))])
    print("allocation", z)
    assert tuple(z) == TARGET


def bits(mask):
    while mask:
        x = mask & -mask
        yield x
        mask -= x


def extract(rows, count, total):
    # Single-bit vertex names make unions and intersections literal.
    A = {1 << i: r for i, r in enumerate(rows)}
    full = (1 << len(rows)) - 1
    triangles = []
    for u in A:
        for v in bits(A[u] & -(2*u)):
            for w in bits(A[u] & A[v] & -(2*v)):
                triangles.append((u, v, w))
    for x, y in combinations(A, 2):
        if A[x] & y:
            continue
        c = A[x] & A[y]
        X, Y = A[x] ^ c, A[y] ^ c
        qs, ss = [], []
        for u in bits(X):
            v = A[u] & X
            for w in bits(A[u] & Y):
                z = A[w] & Y
                if u < v and A[v] & z:
                    qs.append(x | y | u | v | w | z)
                t = A[u] & A[w]
                if t:
                    for a in bits(A[t] & c):
                        ss.append(x | y | u | w | a | t)
        for q in qs:
            total[10] += count * (q == full)
            total[11] += count * sum((q | r) == full for r in qs)
            total[12] += count * sum((q | r) == full for r in ss)
        if c.bit_count() != 2 or x > (c & -c):
            continue
        a, b = bits(c)
        Q = x | y | c
        sides = (x, a, y, b)
        es, ms = [], []
        for u, v, w in triangles:
            mask = u | v | w
            if Q & mask:
                continue
            labels = {Q & A[t] for t in (u, v, w)}
            for i in range(4):
                j, k, l = (i+1)%4, (i+2)%4, (i+3)%4
                if labels == {sides[i], sides[j], sides[l]}:
                    ms.append((i, mask | Q))
                if labels == {sides[i], sides[j], sides[k] | sides[l]}:
                    es.append((i, mask | Q))
        total[1] += count * sum(m == full for _, m in es)
        total[4] += count * sum(m == full for _, m in ms)
        for (i, r), (j, s) in combinations(es, 2):
            if r | s == full:
                assert i != j
                total[2 + (abs(i-j) == 2)] += count
        for (i, r), (j, s) in product(ms, es):
            if r | s == full:
                total[5 + ((i-j) % 4 > 1)] += count
        for (i, r), (j, s) in product(ms, repeat=2):
            if r | s == full and i <= j:
                total[7 + min(j-i, 4-(j-i))] += count


def regenerate(catalogue, data):
    assert sha256(catalogue.read_bytes()).hexdigest() == (
        "2cf879fc5e5603f3a6c48f6c2e2c7b2b23e4533206c1c3b946bf1d232881145d")
    assert sha256(data.read_bytes()).hexdigest() == (
        "0b78eb2cfc0966f66d72b083f71315e4a079e4b25f59f276c58dd93d189b49df")
    code = run_path(str(catalogue))
    counts = json.loads(data.read_text())["induced_counts"]
    tables = code["build"](10)
    graphs = tables[0]
    assert len(graphs) == len(counts) == 48965
    rhs = [1] + counts
    checks = 0
    for eq in code["identities"](tables, 99, 14):
        assert sum(rhs[i]*v for i, v in eq.items()) == 0
        checks += 1
    assert checks == 180445
    assert (counts[262], counts[291], counts[307]) == (1004778, 268056, 243)
    z = [counts[16]] + [0]*12
    for g, count in zip(graphs, counts):
        if len(g) >= 6 and count:
            extract(g, count, z)
    print("Davis", z)
    assert tuple(z) == TARGET


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (1, 3):
        raise SystemExit("Usage: python3 moments.py [subgraph_counts.py counts.json]")
    if len(sys.argv) == 3:
        regenerate(*map(Path, sys.argv[1:]))
    allocation()
