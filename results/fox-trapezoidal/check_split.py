"""Check a mixture of split, symmetric and uncoupled pieces by tree enumeration."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_first import signed_map
from check_skew import determinant
from check_transformations import VALUES, laplacian, merged, pairs, weighted


def samples():
    """A marked cycle with a fan of double edges and an optional pendant cycle."""
    for n, length, extra in product((3, 4, 5, 6), (0, 1, 2), (0, 2)):
        # At vertex zero the first cycle, positive path and pendant cycle meet.
        hub = n + length + extra
        rotation = [[] for _ in range(hub + 1)]
        for i in range(n):
            rotation[i] = [(i-1) % n, (i+1) % n]
        rotation[0].append(hub)
        rotation[1].append(hub)
        if length:
            rotation[0].append(n)
            for i in range(n, n+length):
                rotation[i] = [i-1 if i > n else 0, hub]
                if i+1 < n+length:
                    rotation[i].append(i+1)
        if extra:
            i = n+length
            rotation[0].extend([i, i+1])
            rotation[i] = [i+1, 0]
            rotation[i+1] = [0, i]
        rotation[hub] = [0, 1] + list(range(n+length-1, n-1, -1))

        def multiplicity(u, v):
            if v == hub:
                return 2 if u == 1 else 1
            return 2 if n <= v < n+length else 1

        yield n, length, extra, signed_map(rotation, {hub}, multiplicity)


def root_determinant(n, arcs):
    """One principal cofactor for each weak component."""
    label = list(range(n))
    start, end = Counter(), Counter()
    for u, v, h in arcs:
        start[u] += h
        end[v] += h
        a, b = label[u], label[v]
        label = [a if i == b else i for i in label]
    if start != end:
        raise AssertionError("unbalanced graph")
    matrix = laplacian(n, arcs)
    kept = [i for i in range(n) if i not in label]
    return determinant([[matrix[i][j] for i in kept] for j in kept])


def split(n, length, extra, data, counts):
    _, m, primal, dual, pos, _ = data
    # Every orientation choice here refers to the graph actually being counted.
    def kind(u, v):
        if max(u, v) < n:
            return "split"
        return "symmetric" if max(u, v) < n+length else "free"

    cycle = [edge for edge, keep in zip(primal, pos)
             if keep and kind(*edge) == "split"]
    if len(cycle) != n:
        raise AssertionError("wrong cycle")
    # The other marked vertex is 1. Its mixed row gives the two terminals in B.
    # Endpoint order is immaterial for a balanced two-terminal network.
    endpoints = Counter()
    for (u, v), (f, g), keep in zip(primal, dual, pos):
        if keep and kind(u, v) == "split":
            # Recover dual direction from the primal direction and the
            # rotation (the raw face list used ascending primal endpoints).
            if u > v:
                f, g = g, f
            sign = int(v == 1) - int(u == 1)
            endpoints[f] -= sign
            endpoints[g] += sign
    if sorted(x for x in endpoints.values() if x) != [-1, 1]:
        raise AssertionError(("terminals", n, length, extra, endpoints))
    r, s = [i for i in endpoints if endpoints[i]]
    t = 2*length
    shift = n-1 + t + extra
    for x, y, z, w in VALUES:
        arcs = []
        index = m+n-1
        for u, v in cycle:
            arcs.append((r if not u else m+u-1, r if not v else m+v-1, x))
            arcs.append((s if not v else m+v-1, s if not u else m+u-1, y))
        for (u, v), (f, g), keep in zip(primal, dual, pos):
            if not keep:
                arcs.extend(weighted([(f, g)], w, z))
            elif kind(u, v) == "symmetric":
                arcs.extend(weighted([(f, index)], 2*x, 2*x))
                arcs.extend(weighted([(index, g)], 2*y, 2*y))
                index += 1
        if extra:
            for (u, v), keep in zip(primal, pos):
                if keep and kind(u, v) == "free":
                    a = index if not u else index+1+u-(n+length)
                    b = index if not v else index+1+v-(n+length)
                    arcs.extend(weighted([(a, b)], x, y))
            index += extra+1
        actual = root_determinant(index, arcs)
        expected = sum(mult * 4**t * x**(shift-a)*y**(shift-b) * z**c * w**d
                       for (a, b, c, d), mult in counts.items())
        if actual != expected:
            raise AssertionError((n, length, extra, actual, expected))
    return merged(counts, shift)


if __name__ == "__main__":
    maps = total = comparisons = 0
    for n, length, extra, diagram in samples():
        counts = pairs(diagram)
        comparisons += split(n, length, extra, diagram, counts)
        total += sum(counts.values())
        maps += 1
    print(maps, "maps,", total, "tree pairs,", len(VALUES)*maps, "determinants,",
          comparisons, "merged comparisons")
