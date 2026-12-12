"""Exact interpolation check for the large independent set theorem."""

import json
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

from check_independence import edge, flag, images, orbits, root

FILE = Path(__file__).with_name("large_independent_set.json")
UNIT = 47 * 10000
CENT = UNIT // 100
DYNAMIC = {"stat", "min", "sl", "sh", "square"}
HIDDEN = {"stat", "sl", "sh", "square"}


def prepare(data):
    assert data["percent"] == 50
    linear = defaultdict(list)
    for endpoint, tag, key, *param, wt in data["linear"]:
        assert endpoint in ({-1} if tag in DYNAMIC else {0, 1})
        assert tag in ("mass", "stat", "square", "side")
        assert tag in ("mass", "stat") or wt >= 0
        if tag == "square":
            assert param == [4]
        else:
            assert not param
        r = 4 if tag == "mass" else 3
        g = key // 4**r
        c = tuple(key // 4**i % 4 for i in range(r))
        fixed = r == 4 or tag == "square"
        for h, y in set(images(g, c, fix=fixed, swap=(tag not in HIDDEN))):
            linear[r, tag in HIDDEN, root(h, y, r)].append(
                (endpoint, tag, param[0] if param else 0, wt)
            )

    cuts = defaultdict(list)
    for endpoint, r, key, plus, zero, wt in data["cuts"]:
        assert endpoint in (0, 1) and 0 <= r <= 3 and wt >= 0
        assert not set(plus).intersection(zero)
        signs = defaultdict(lambda: -1, {u: 1 for u in plus})
        signs.update({u: 0 for u in zero})
        cuts[r, key].append((endpoint, wt, signs))

    squares = defaultdict(list)
    for desc, types, rows in data["squares"]:
        endpoint, tag, r, key, *vertex = desc
        assert endpoint in ({-1} if tag in DYNAMIC else {0, 1})
        if tag == "core":
            assert r in (1, 3)
            k = (5 - r) // 2
        elif tag in ("side", "high"):
            assert r == 1
            k = 1
        elif tag in ("sl", "sh"):
            assert r == key == 1
            k = 1
        else:
            assert tag in ("min", "max", "mono") and r == 2
            k = 1
        if tag in ("min", "max", "mono"):
            assert len(vertex) == 1 and 0 <= vertex[0] < r
        else:
            assert not vertex
        assert types and len(types) == len(set(types))
        assert rows and all(len(v) == len(types) for v in rows)
        columns = dict(zip(types, zip(*rows)))
        entries = {
            (i, j): sum(a * b for a, b in zip(x, y))
            for i, x in columns.items()
            for j, y in columns.items()
        }
        squares[r, tag in HIDDEN, key].append(
            (endpoint, k, tag, vertex[0] if vertex else 0, entries)
        )
    return linear, cuts, squares


def score(g, c, linear, cuts, squares):
    # A pair of integer scores gives the values at u = 0 and u = 8/100.
    total = [0, 0]
    labels = tuple(int(x != 0) for x in c)

    def term(tag, i, j, t=0):
        u = j * 8
        v = 16 - u
        if tag == "core":
            return UNIT
        if tag == "mass":
            return CENT * (100 * (c[4] == 0) - 50)
        if tag == "stat":
            return CENT * (100 * edge(g, 3, 4) * (c[3] == c[4] != 0) + u - 8)
        if tag == "min":
            return CENT * (100 * edge(g, i, 4) - 2 * (u if c[i] == 0 else v))
        if tag == "max":
            return UNIT * ((c[4] == 0) - edge(g, i, 4))
        if tag == "mono":
            return UNIT * edge(g, i, 4) * (1 - 2 * (c[i] == c[4] != 0))
        if tag == "high":
            return CENT * (32 - 100 * edge(g, 3, 4))
        if tag == "side":
            return CENT * (100 * edge(g, 3, 4) * (c[3] != 0 and c[4] != 0) - 8)
        if tag in ("sl", "sh"):
            h = CENT * (v * (c[0] != 0) - 100 * edge(g, 0, 4) * (c[0] == c[4] != 0))
            return h if tag == "sl" else UNIT * edge(g, 0, 4) * (c[4] == 0) - h
        assert tag == "square"
        if c[0] != 0:
            return 0
        d = edge(g, 0, 3)
        d2 = d * edge(g, 0, 4)
        h2 = d2 * (2 * (c[3] == c[4]) - 1)
        return UNIT * (h2 - d2) + 4 * CENT * u * d + (UNIT // 10000) * (4*t*t - 8*t*u)

    def add(endpoint, tag, vertex, wt, param=0):
        for j in ((0, 1) if endpoint == -1 else (endpoint,)):
            total[j] += wt * term(tag, vertex, j, param)

    for r in range(5):
        for hidden in (False, True):
            key = root(g, labels if hidden else c, r)
            for endpoint, tag, t, wt in linear.get((r, hidden, key), ()):
                add(endpoint, tag, 0, wt, t)
            flags = {}
            for endpoint, k, tag, i, entries in squares.get((r, hidden, key), ()):
                if k not in flags:
                    if hidden:
                        assert r == k == 1
                        flags[k] = tuple(2 * edge(g, 0, h) + (c[h] == 0) for h in (1, 2))
                    else:
                        flags[k] = (
                            flag(g, c, r, range(r, r + k)),
                            flag(g, c, r, range(r + k, r + 2*k)),
                        )
                add(endpoint, tag, i, entries[flags[k]])
        tests = cuts.get((r, root(g, c, r)))
        if tests:
            a, b = flag(g, c, r, (r,)), flag(g, c, r, (r+1,))
            for j, wt, signs in tests:
                x, y = signs[a], signs[b]
                value = UNIT * edge(g, r, r+1) * (1 + x*y) if x or y else 8 * (UNIT // 47)
                total[j] += wt * (value - 16*CENT)
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run without -O. Assertions are required.")

    def integers(v):
        return type(v) is int or isinstance(v, str) or (
            isinstance(v, list) and all(integers(x) for x in v)
        )

    data = json.loads(FILE.read_text())
    assert all(integers(x) for x in data.values())
    tables = prepare(data)
    top = [None, None]
    total = count = 0
    for orbit in orbits():
        total += len(orbit)
        count += 1
        values = [score(g, c, *tables) for g, c in orbit]
        for j in range(2):
            mean = Fraction(sum(row[j] for row in values), UNIT * len(orbit))
            assert mean < 0, (j, mean, min(orbit))
            if top[j] is None or mean > top[j]:
                top[j] = mean
    assert (count, total) == (469, 67017)
    print("orbits", count, "labelled states", total)
    print("largest averages", *top)


if __name__ == "__main__":
    main()
