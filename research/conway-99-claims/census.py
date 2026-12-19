"""Replay two integer assignments to the Davis order-ten count system.

Use Python 3.12 and pynauty 2.8.8.1. Supply a local conway-99 repository
containing the pinned revision. No optimizer is needed for verification.
"""

from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys

import pynauty

REVISION = "8fe94fac5cd577f24ae9d8571b3fc7639e8113f4"
LOG = "experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01"


def read(repo, path, digest):
    raw = subprocess.check_output(["git", "-C", repo, "show", REVISION + ":" + path])
    if sha256(raw).hexdigest() != digest:
        raise ValueError(path)
    return raw


def certificate(rows):
    if not rows:
        return b""
    return pynauty.certificate(nauty(rows))


def match(graphs):
    """Identify the small cores by their edges, independently of listing order."""
    def test(index, n, edges):
        rows = [0] * n
        for i, j in edges:
            rows[i] |= 1 << j
            rows[j] |= 1 << i
        assert certificate(rows) == certificate(graphs[index])

    square = [(i, (i + 1) % 4) for i in range(4)]

    def caps(*sides):
        return square + [(c, i) for c, s in enumerate(sides, 4)
                         for i in (s, (s + 1) % 4)]

    test(99, 6, caps(0, 2) + [(4, 5)])
    test(307, 7, [(0, i) for i in range(1, 5)] +
         [(1, 2), (3, 4), (1, 5), (3, 5), (2, 6), (4, 6), (5, 6)])
    pair = [(4, 6), (5, 7), (6, 7)]
    test(1212, 8, caps(0, 2) + pair + [(2, 6), (0, 7)])
    test(1217, 8, caps(0, 3) + pair + [(2, 6), (2, 7)])
    test(1222, 8, caps(0, 1, 3) + [(i, 7) for i in range(4, 7)])
    test(1223, 8, caps(0, 1, 2, 3) + [(4, 6), (5, 7)])


def complete(data, core):
    """Use one extension equation with a marked set of size at most two."""
    graphs, levels, aut, children = data
    y = [None] * len(graphs)
    for i, x in core.items():
        y[i] = x
    for n, level in enumerate(levels[:-1]):
        pivot = {}
        for i in level:
            for mask, j in children[i]:
                if mask.bit_count() <= 2:
                    pivot[j] = i, mask
        # Every strict superset of the chosen mask adds more edges.
        for j in sorted(pivot, key=lambda t: -sum(x.bit_count() for x in graphs[t])):
            i, mask = pivot[j]
            g = graphs[i]
            match list(members(mask)):
                case []:
                    q = 99 - n
                case [a]:
                    q = 14 - g[a].bit_count()
                case [a, b]:
                    q = 2 - ((g[a] >> b) & 1) - (g[a] & g[b]).bit_count()
            value = q * aut[i] * y[i]
            for other, l in children[i]:
                if other != mask and other & mask == mask:
                    value -= aut[l] * y[l]
            assert y[j] is None
            y[j], rem = divmod(value, aut[j])
            assert rem == 0 and y[j] >= 0
    assert min(y) >= 0
    return y


def ordinary(graphs, ids, vectors):
    """Delete edge subsets, keeping minimum degree three, for the 48 cuts."""
    index = {certificate(graphs[i]): j for j, i in enumerate(ids)}
    assert len(index) == len(ids) == 550
    results = [[0] * len(ids) for _ in vectors]
    for i in ids:
        if not any(y[i] for y in vectors):
            continue
        g = list(graphs[i])
        edges = [(a, b) for a, b in combinations(range(len(g)), 2)
                 if (g[a] >> b) & 1 and min(g[a].bit_count(), g[b].bit_count()) >= 4]

        def count(start):
            j = index[certificate(g)]
            for result, y in zip(results, vectors):
                result[j] += y[i]
            for t in range(start, len(edges)):
                a, b = edges[t]
                if min(g[a].bit_count(), g[b].bit_count()) < 4:
                    continue
                g[a] ^= 1 << b
                g[b] ^= 1 << a
                count(t + 1)
                g[a] ^= 1 << b
                g[b] ^= 1 << a

        count(0)
    return results


def verify(repo):
    source = read(repo, "experiments/workspace/subgraph_counts.py",
                  "2cf879fc5e5603f3a6c48f6c2e2c7b2b23e4533206c1c3b946bf1d232881145d")
    archived = json.loads(read(repo, LOG + "-round0-rounded-counts.json",
                              "0b78eb2cfc0966f66d72b083f71315e4a079e4b25f59f276c58dd93d189b49df"))
    cuts = json.loads(read(repo, LOG + ".json",
                          "9230f3b8b4f9fa47bd587b9e58bedf57b3710d689e96ae8db11592c88423f07e"))["cuts"]
    # Reuse the same three hash-checked inputs as the c9911 replay.
    module = {"__name__": "subgraph_counts"}
    exec(source, module)
    global nauty, members
    nauty, members = module["nauty"], module["members"]
    data = module["build"](10)
    graphs = data[0]
    assert len(graphs) == 48965
    match(graphs)
    ids = [i for i, g in enumerate(graphs) if all(v.bit_count() >= 3 for v in g)]
    first, second = ({i: 0 for i in ids} for _ in range(2))
    lines = Path(__file__).with_name("counts.tsv").read_text().splitlines()
    last = -1
    for line in lines[1:]:
        i, x, z = map(int, line.split())
        assert i > last and i in first and min(x, z) >= 0
        first[i], second[i], last = x, z, i
    vectors = [archived["induced_counts"], complete(data, first), complete(data, second)]
    for n, equation in enumerate(module["identities"](data, 99, 14), 1):
        for y in vectors:
            assert not sum(c * (y[j - 1] if j else 1) for j, c in equation.items())
    assert n == 180445
    ordinary_counts = ordinary(graphs, ids, vectors)
    assert ordinary_counts[0] == archived["rounded_core_values"]
    zeros = archived["required_zero_coordinates"]
    assert len(zeros) == 59 and 521 in zeros and len(cuts) == 48
    for i, (x, y) in enumerate(zip(ordinary_counts, vectors)):
        assert not any(x[j] for j in zeros)
        held = [sum(a * b for a, b in zip(c["coefficients"], x, strict=True)) for c in cuts]
        assert min(held) >= 0
        if i == 0:
            assert held == archived["exact_held_cut_values"]
        p, h, o, m, d = (y[j] for j in [99, 307, 1212, 1217, 1223])
        first_lhs = 4 * h + 6 * p - d
        second_lhs = 7 * h + m + o + 12 * p - 2 * d
        assert (first_lhs > 6237) == (i == 1)
        assert (second_lhs > 12474) == (i == 2)
        digest = sha256("".join(f"{t}\n" for t in y).encode()).hexdigest()
        print(i, "equations", n, "least retained cut", min(held),
              "left sides", first_lhs, second_lhs, "sha256", digest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    verify(sys.argv[1])
