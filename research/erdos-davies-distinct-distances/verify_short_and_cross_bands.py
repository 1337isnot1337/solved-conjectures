"""Exact integer checks of the offset and row-budget steps, not the theorem."""

from random import Random


def fold(angle, period):
    a = angle % period
    return min(a, period - a)


def offsets():
    cases = 0
    for k in range(3, 25):
        for q in range(3, 21):
            for p in range(1, (q + 1) // 2):
                if 2 * p >= q:
                    continue
                circumference = k * q
                within = {fold(q * j, circumference) for j in range(k)}
                cross = [fold(q * j + p, circumference) for j in range(k)]
                assert len(set(cross)) == k
                assert not within.intersection(cross)
                separation = min(p, q - 2 * p)
                for j, band in enumerate(cross):
                    assert min(abs(band - b) for b in (within | set(cross)) - {band}) >= separation
                    # Exact folded band yields one partner per pin in either phase.
                    i = (3 * j + 1) % k
                    a = q * i
                    b = q * i + p
                    assert [
                        u for u in range(k)
                        if fold(q * u + p - a, circumference) == band
                    ] == [(i + j) % k]
                    assert [
                        u for u in range(k)
                        if fold(q * u - b, circumference) == band
                    ] == [(i - j) % k]
                cases += 1
    return cases


def palettes():
    rng = Random(657)
    for _ in range(3000):
        g = rng.randrange(2, 200)
        n = rng.randrange(1, g + 1)
        s = g - n
        labels = list(range(g))
        row_a = set(rng.sample(labels, n))
        row_b = set(rng.sample(labels, n))
        lo = rng.randrange(g)
        hi = rng.randrange(lo + 1, g + 1)
        band = set(range(lo, hi))
        a, b = row_a & band, row_b & band
        assert abs(len(a) - len(b)) <= s
        assert len(a ^ b) <= 2 * s
        if len(a) > s:
            assert b
        if len(a) == len(b):
            assert abs(2 * (sum(a) - sum(b))) <= len(a ^ b) * (hi - lo - 1)


if __name__ == "__main__":
    n_cases = offsets()
    palettes()
    print(f"Verified {n_cases} exact folded-phase grids and 3000 pinned palettes.")
