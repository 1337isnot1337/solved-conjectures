"""Small examples for EARLY.md. No computation is needed for the theorem."""

from collections import Counter

from check_thin import hooks, partitions, transpose


def gap_sets(k):
    """All additive submonoids with every number above k adjoined."""

    def visit(j, present):
        if j > k:
            yield [h for h in range(1, k + 1) if h not in present]
            return
        if j in present:
            yield from visit(j + 1, present)
            return
        yield from visit(j + 1, present)
        added = {a + t for a in present for t in range(j, k + 1 - a, j)}
        yield from visit(j + 1, present | added)

    # The case with no gaps has no strict inequality to check.
    yield from visit(2, {0})


def differences(a, k):
    d = [1] + [0] * k
    for j in range(1, k + 1):
        excess = a[j] - 1 - int(j == 1)
        for _ in range(excess):
            for t in range(j, k + 1):
                d[t] += d[t - j]
        if excess < 0:
            assert excess == -1
            for t in range(k, j - 1, -1):
                d[t] -= d[t - j]
    return d


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    assert differences(Counter(hooks((4, 2))), 3)[3] == -1
    shape_count = gap_count = comparison_count = 0
    for n in range(7, 45):
        k = n // 2
        gs = list(gap_sets(k)) if n <= 30 else []
        for shape in partitions(n, n):
            if shape[0] == shape[-1] or shape < transpose(shape):
                continue
            h = Counter(hooks(shape))
            for g in gs:
                assert sum(h[j] for j in g) > len(g), (shape, g)
            gap_count += len(gs)
            assert min(differences(h, k)) >= 0, shape
            shape_count += 1
            comparison_count += k
    print("nonrectangles", shape_count)
    print("shape and gap set pairs", gap_count)
    print("consecutive comparisons", comparison_count)


if __name__ == "__main__":
    main()
