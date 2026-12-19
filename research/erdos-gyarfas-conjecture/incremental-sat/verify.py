#!/usr/bin/env python3
"""Replay positive-subgraph proof trees for two cases of Erdős 64.

For a diameter bound D, the girth is at most 2D+1. Otherwise a (D+1)-edge
shortest-cycle arc and a shorter path give a cycle of length at most 2D+1.
The second certificate additionally assumes girth at least seven.

At each line, suppose that the current labeled graph H is a subgraph of a
counterexample.  The next recursive calls exclude graphs obtained by adding
one fresh neighbor or one path with all internal vertices outside H.  Nothing
requires H to be induced.  The two tests exhaust the ways that H could occur.

* vX requires a missing neighbor of X.  It may be new or already named.
* A string of digits labels H.  A short path between vertices with labels
  0 and D+1 must have some segment shorter than the label difference of its
  ends, after cutting the path at every named vertex.  This segment is a new
  edge or a path with new internal vertices.  All possibilities are checked.

An unlisted path is excluded only by a simple complementary path inside H.
This script searches for such paths itself.  The search that produced the
tree is not part of the trust base.  Run with Python 3.10+ and assertions on.
"""

import lzma
from collections import Counter
from itertools import pairwise
from pathlib import Path

FORBIDDEN = (4, 8, 16)
TREES = (
    ("diameter4.txt.xz", 4, (3, 5, 6, 7, 9)),
    ("diameter5-girth7.txt.xz", 5, (7, 9, 10, 11)),
)


def complementary_path(graph, start, end, lengths):
    """Find a simple start-to-end path of one of the specified lengths."""
    longest = max(lengths, default=0)
    seen = {start}

    def visit(vertex, depth):
        for neighbor in graph[vertex]:
            if neighbor == end:
                if depth + 1 in lengths:
                    return True
            elif depth + 1 < longest and neighbor not in seen:
                seen.add(neighbor)
                if visit(neighbor, depth + 1):
                    return True
                seen.remove(neighbor)
        return False

    return visit(start, 0)


def verify_tree(rows, girth, diameter):
    stats = Counter()
    witness_lengths = {
        k: {length - k for length in (*range(3, girth), *FORBIDDEN) if length > k}
        for k in range(1, diameter + 1)
    }

    def check(graph):
        n = len(graph)
        tag, *raw = next(rows).split()
        children = [tuple(map(int, word.split(","))) for word in raw]
        stats["nodes"] += 1
        stats["max_order"] = max(stats["max_order"], n)
        if not children:
            stats["leaves"] += 1

        def covered(a, b, k):
            return (min(a, b), max(a, b), k) in children or complementary_path(
                graph, a, b, witness_lengths[k]
            )

        if tag.startswith("v"):
            x = int(tag[1:])
            assert 0 <= x < n and len(graph[x]) < 3
            assert (x, -1, 1) in children
            for y in range(n):
                if x != y and y not in graph[x]:
                    assert covered(x, y, 1)
        else:
            labels = list(map(int, tag))
            assert len(labels) == n and min(labels) == 0 and max(labels) == diameter + 1
            for a in range(n):
                for b in graph[a]:
                    assert abs(labels[a] - labels[b]) <= 1
                for b in range(a):
                    for k in range(1, abs(labels[a] - labels[b])):
                        assert covered(a, b, k)

        for a, b, k in children:
            assert 0 <= a < n and 1 <= k <= diameter
            if b == -1:
                assert k == 1
                extension = [a, n]
            else:
                assert a < b < n
                extension = [a, *range(n, n + k - 1), b]
            child = [adj.copy() for adj in graph]
            child.extend([] for v in extension if v >= n)
            for u, v in pairwise(extension):
                assert u != v and v not in child[u]
                child[u].append(v)
                child[v].append(u)
            check(child)

    check([[(i - 1) % girth, (i + 1) % girth] for i in range(girth)])
    return stats


def main():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
    total = 0
    for filename, diameter, girths in TREES:
        with lzma.open(Path(__file__).with_name(filename), "rt", encoding="ascii") as rows:
            for girth in girths:
                counts = verify_tree(rows, girth, diameter)
                total += counts["nodes"]
                print(f"diameter ≤ {diameter}, girth {girth}: {dict(counts)}", flush=True)
            assert next(rows, None) is None
    print(f"Verified {total} proof nodes.")


if __name__ == "__main__":
    main()
