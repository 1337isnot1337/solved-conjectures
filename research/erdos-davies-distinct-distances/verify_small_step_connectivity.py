"""Finite checks for the small-step connectivity checkpoint."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random


def squared(p, q):
    return sum((a - b) ** 2 for a, b in zip(p, q))


def bin_for(q, s):
    z = q / (s * s)
    return isqrt(z.numerator // z.denominator)


rng = Random(657)
checks = 0
for sample in range(180):
    # A dense path, disconnected points, and irregular bin occupancies.
    points = [(0, 0)]
    for _ in range(11):
        a, b = points[-1]
        points.append((a + 1, b + rng.randrange(-1, 2)))
    points += [(rng.randrange(13), rng.randrange(31)) for _ in range(7)]
    points = list(dict.fromkeys(points))
    q = {(a, b): Fraction(squared(a, b)) for a in points for b in points}
    palette = set(q.values()) - {0}
    for s in (Fraction(1), Fraction(3, 2), Fraction(2), Fraction(9, 4)):
        counts = Counter(bin_for(v, s) for v in palette)
        for pin in points:
            bins = {v: bin_for(q[pin, v], s) for v in points}
            adj = {v: {w for w in points if q[v, w] <= s * s} for v in points}
            for v in points:
                assert all(abs(bins[v] - bins[w]) <= 1 for w in adj[v])
            for cutoff in (1, 2, 4):
                unseen = set(points)
                heavy = sum(c > cutoff for c in counts.values())
                light = sum(w != pin and counts[bins[w]] <= cutoff for w in points)
                while unseen:
                    stack = [unseen.pop()]
                    reached = set(stack)
                    while stack:
                        for w in adj[stack.pop()] & unseen:
                            unseen.remove(w)
                            reached.add(w)
                            stack.append(w)
                    visited = {bins[w] for w in reached}
                    assert max(visited) - min(visited) + 1 == len(visited)
                    assert len(visited) <= heavy + light + 1
                    checks += 1
    for x, y in combinations(points, 2):
        a = rng.choice(points)
        diff = q[a, x] - q[a, y]
        doubled_offset = sum((2*p-u-v)*(v-u) for p,u,v in zip(a, x, y))
        assert diff == doubled_offset
        checks += 1
print(f"{checks} exact bin-component and bisector checks passed")
