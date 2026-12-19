"""Replay the order-ten count repair in INTEGER.md with the pinned Davis inputs."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path
import sys

import pynauty

from check_joint import isomorphisms


def digest(path, expected):
    data = Path(path).read_bytes()
    assert sha256(data).hexdigest() == expected
    return data


def recover(data, counts):
    """Fill the order-ten entries having a vertex of degree at most two."""
    graphs, levels, aut, children = data
    pivots = {}
    for i in levels[9]:
        for mask, j in children[i]:
            if mask.bit_count() <= 2:
                pivots[j] = i, mask
    for j in sorted(pivots, key=lambda j: -sum(x.bit_count() for x in graphs[j])):
        i, mask = pivots[j]
        g = graphs[i]
        vertices = [v for v in range(9) if mask >> v & 1]
        if not vertices:
            q = 90
        elif len(vertices) == 1:
            q = 14-g[vertices[0]].bit_count()
        else:
            a, b = vertices
            q = 2-((g[a] >> b) & 1)-(g[a] & g[b]).bit_count()
        s = q*aut[i]*counts[i] - sum(aut[k]*counts[k] for m, k in children[i]
                                     if m != mask and m & mask == mask)
        counts[j], remainder = divmod(s, aut[j])
        assert remainder == 0 and counts[j] >= 0


def ordinary(graphs, counts, nauty):
    """Count non-induced copies by deleting edge subsets as in PR 1963."""
    ids = [i for i, g in enumerate(graphs) if all(x.bit_count() >= 3 for x in g)]
    label = lambda g: pynauty.certificate(nauty(g)) if g else b""
    index = {label(graphs[i]): j for j, i in enumerate(ids)}
    assert len(index) == 550
    totals = [0]*len(ids)
    for i in ids:
        g = list(graphs[i])
        edges = [(u, v) for u, v in combinations(range(len(g)), 2) if g[u] >> v & 1]

        def visit(start):
            totals[index[label(g)]] += counts[i]
            for j in range(start, len(edges)):
                u, v = edges[j]
                if min(g[u].bit_count(), g[v].bit_count()) > 3:
                    g[u] ^= 1 << v
                    g[v] ^= 1 << u
                    visit(j+1)
                    g[u] ^= 1 << v
                    g[v] ^= 1 << u

        visit(0)
    return totals


def replay(generator, point, cuts):
    digest(generator, "2cf879fc5e5603f3a6c48f6c2e2c7b2b23e4533206c1c3b946bf1d232881145d")
    reference = json.loads(digest(point, "0b78eb2cfc0966f66d72b083f71315e4a079e4b25f59f276c58dd93d189b49df"))
    held = json.loads(digest(cuts, "9230f3b8b4f9fa47bd587b9e58bedf57b3710d689e96ae8db11592c88423f07e"))["cuts"]
    code = run_path(generator)
    data = code["build"](10)
    graphs = data[0]
    before = reference["induced_counts"]
    counts = before.copy()
    assert len(graphs) == len(counts) == 48965
    changes = Path(__file__).with_name("repair.txt").read_text().splitlines()
    assert len(changes) == 25
    for line in changes:
        i, old, new = map(int, line.split())
        assert len(graphs[i]) == 10 and all(x.bit_count() >= 3 for x in graphs[i])
        assert counts[i] == old and new >= 0
        counts[i] = new
    recover(data, counts)
    assert counts[:6535] == before[:6535] and min(counts) >= 0
    raw = "".join(f"{x}\n" for x in counts).encode()
    assert sha256(raw).hexdigest() == "6093d853c579df7b6a690f2f5cbbeed00868775f6dda18b25c0f47a06a9055ee"
    total = 0
    for eq in code["identities"](data, 99, 14):
        assert sum(a*(counts[t-1] if t else 1) for t, a in eq.items()) == 0
        total += 1
    assert total == 180445
    x = ordinary(graphs, counts, code["nauty"])
    assert all(x[i] == 0 for i in reference["required_zero_coordinates"])
    values = [sum(t*z for t, z in zip(x, c["coefficients"], strict=True)) for c in held]
    assert len(values) == 48 and min(values) == 3424
    # Opposite-edge inequality linked in INTEGER.md, using the ordinary-count indexing.
    score = (2101561 - 1485*x[1] - 1350*x[2] - 243*(x[4]+x[5])
             + 378*x[7] + 54*x[8] + 81*(x[17]+2*x[21]+x[27]+x[33])
             - 27*(x[249]+x[307]))
    assert score == 43
    first = Path(__file__).with_name("integer.cuts").read_text().splitlines()[0]
    row = list(map(int, first.split()))
    support = set(row[::2])
    for line in Path(__file__).with_name("integer.txt").read_text().splitlines():
        j, n, *g = map(int, line.split())
        if j in support:
            assert before[j] == n and isomorphisms(g, graphs[j])
            support.remove(j)
    assert not support
    pair_score = sum(counts[i]*c for i, c in zip(row[::2], row[1::2]))
    assert pair_score == 40
    print("All", total, "identities passed. Minimum of the 48 cuts", min(values))
    print("Opposite-edge score", score, "and contact score", pair_score)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    replay(*sys.argv[1:])
