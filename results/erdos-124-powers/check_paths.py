"""Check the two translation paths from Sections 2 and 3 on small parameters."""


def far_pairs():
    instances = pairs = 0
    for t in range(1, 18):
        for x in range(t + 1, 130):
            for length in range(x, x + t):
                # x + delta is a multiple of t and delta + t fits.
                for delta in range((-x) % t, min(6 * t, length - t) + 1, t):
                    instances += 1
                    edges = set()
                    for u in range(length - t, x):
                        pairs += 1
                        v = u + t - x
                        w = u % t
                        assert 0 <= v < t and 0 <= u < length
                        assert (w + delta) % t == v and w + delta < length
                        for side, low, high in [(0, w, u), (1, v, w + delta)]:
                            assert 0 <= low <= high < length
                            assert (high - low) % t == 0
                            for a in range(low, high, t):
                                assert (side, a) not in edges
                                edges.add((side, a))
    return instances, pairs


def nearby_pairs():
    instances = pairs = 0
    for t in range(2, 33):
        for m in range(2, 8):
            for step in range(-t, t + 1):
                x = m * (t + step)
                if abs(step) * m >= t or x <= t:
                    continue
                for length in range(max(x + (t + 1) // 2, 2 * t), x + t):
                    instances += 1
                    for u in range(length - t, x):
                        pairs += 1
                        a = u + t - x
                        assert 0 <= a < t
                        for shift in [t] + [step] * m + [t] * (m - 2):
                            a += shift
                            assert 0 <= a < length
                        assert a == u
    return instances, pairs


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions for the path checks.")
    for check, expected in [(far_pairs, (82528, 481738)), (nearby_pairs, (16794, 107918))]:
        instances, pairs = check()
        assert (instances, pairs) == expected
        print(f"{check.__name__} checked {pairs} pairs in {instances} instances")
