"""Exact finite cross-checks for Sections 4 and 5. No numerical limits are used."""


def distance(a, m):
    return min(a % m, (-a) % m)


def dyadic_checks():
    count = 0
    for period in range(1, 258):
        for a in range(period):
            largest = 0
            for j in range(9):
                largest = max(largest, 8 * distance(a << j, period))
                scaled = (8 << j) * distance(a, period)
                assert (largest <= period) == (scaled <= period)
                assert (largest < period) == (scaled < period)
                count += 1
    return count


def residue_checks():
    shifts = families = 0
    for p in range(5, 18):
        for q in range(1, 16):
            period = p * q
            for support in ({q}, {0, q}):
                sums = {(x + y) % period for x in support for y in support}
                assert len(sums) == 2 * len(support) - 1
                families += 1
            for k in range(period):
                # Centered one-class obstruction, with radius strictly below 1/(2p).
                if 2 * distance(k * q, period) < q:
                    assert k * q % period == 0
                for t in range(period):
                    # Test every character and translate on the whole period.
                    radius = max(distance(k * (a - t), period) for a in (0, q))
                    if 2 * radius < q:
                        assert all(distance(k * (a - t), period) <= radius
                                   for a in range(0, period, q))
                    shifts += 1
    return families, shifts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print(f"{dyadic_checks()} dyadic comparisons with both endpoint conventions")
    families, shifts = residue_checks()
    print(f"{families} residue families and {shifts} character-translate pairs")
