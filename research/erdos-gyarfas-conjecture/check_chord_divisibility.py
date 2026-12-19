"""Finite checks of the chord intervals and the corrected cycle lengths."""

from itertools import combinations, product


def compatible(e, f):
    (x, y), (u, v) = sorted((e, f))
    return len({x, y, u, v}) == 4 and (not x < u < y < v or (y - u) % 4 == 0)


def inside(e, f):
    return e[0] < f[0] < f[1] < e[1]


def forests():
    """Overcount by testing just the span and crossing conditions."""
    candidates = [(x, y) for x, y in combinations(range(33), 2)
                  if y - x >= 9 and (y - x) % 8 == 1]
    families = leaves = unary = 0
    for k in range(1, 5):
        for edges in combinations(candidates, k):
            if not all(compatible(e, f) for e, f in combinations(edges, 2)):
                continue
            families += 1
            used = set().union(*edges)
            for chord in edges:
                x, y = chord
                inner = [f for f in edges if inside(chord, f)]
                if not inner:
                    leaves += 1
                    for a in range(2, (y - x - 1) // 2, 4):
                        assert y - a not in used
                page = [f for f in inner if (f[0] - x) % 2 == 0]
                children = [f for f in page if not any(inside(g, f) for g in page)]
                if len(children) == 1:
                    unary += 1
                    u, v = children[0]
                    assert max(u - x, y - v) >= 4
                    if u - x >= 4:
                        assert x + 2 not in used
                    if y - v >= 4:
                        assert y - 2 not in used
    print("families, minimal intervals, single-child intervals", families, leaves, unary)


def corrected_cycles():
    count = 0
    for d in range(9, 130, 8):
        step = d - 1
        # Six consecutive disjoint chord intervals along the first rail.
        xs = [j * (d + 3) for j in range(6)]
        ys = [x + d for x in xs]
        for a in range(2, step // 2, 4):
            ws = [y - a for y in ys]
            # Target coordinates on a disjoint, increasing second rail.
            zs = [10 * step + 2 * j * step - (w - ws[0]) for j, w in enumerate(ws)]
            assert all(w < z for w, z in zip(ys, zs))
            assert zs == sorted(set(zs))
            for choices in product((0, 1), repeat=4):
                trace = list(range(ws[0], xs[0] - 1, -1)) + [ys[0]]
                for j, use in enumerate(choices, 1):
                    trace.extend(range(trace[-1] + 1, xs[j] + 1))
                    if use:
                        trace.append(ys[j])
                    else:
                        trace.extend(range(xs[j] + 1, ys[j] + 1))
                trace.extend(range(trace[-1] + 1, ws[-1] + 1))
                trace.extend(range(zs[-1], zs[0] - 1, -1))
                assert len(trace) == len(set(trace))
                allowed = set(zip(xs, ys)) | set(zip(ws, zs))
                for v, w in zip(trace, trace[1:] + trace[:1]):
                    assert abs(v - w) == 1 or (min(v, w), max(v, w)) in allowed
                baseline = ws[-1] - ws[0] + zs[-1] - zs[0]
                assert len(trace) == baseline + step + 4 - 2 * a - step * sum(choices)
                count += 1
        assert {(4 - 2 * a) % step for a in range(2, step // 2, 4)} == set(range(0, step, 8))
    print("corrected cycles", count)


if __name__ == "__main__":
    forests()
    corrected_cycles()
