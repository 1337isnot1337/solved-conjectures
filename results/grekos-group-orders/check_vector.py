"""Check the integer budgets in the block proof independently of the vectors."""


def collisions(p, H, t, old, left, right):
    # Fix how many times each atom in the earlier block occurs on each side.
    length = H - old
    counts = [0, 0, 0]
    for a in range(1, p):
        b = p - a
        for v in range(length + 1):
            l = left - a * (length - v)
            r = right - b * v
            if min(l, r) < 0:
                continue
            if a == p - 1:
                continue  # reversed orientation is tested at a=1
            if a != 1:
                # The block sum would be a shorter old word by division by a.
                inv = pow(a, -1, p)
                assert inv * r + (p - inv) * l < length
                counts[0] += 1
                continue
            # j common terms, u residual on the left, w residual on the right.
            for j in range(min(l, r) + 1):
                for u in range(l - j + 1):
                    for w in range(r - j + 1):
                        cost = (p - 1) * u + w
                        # e repeated positions. Retain only lengths possible
                        # for the earlier block sum before it was adjoined.
                        for e in range(min(max(0, u - 1), (cost - length) // p) + 1):
                            assert old >= 0
                            r0 = H - 1 - (p - 1) * old
                            assert r0 + cost <= 2 * H - 1
                            bound = r0 - u + p * e + v + (p - 1) * j
                            assert bound < H - t
                            if bound == H - 1 - t:
                                assert cost - p * e == length
                                counts[2] += 1
                            counts[1] += 1
    return counts


def budget_checks(top):
    counts = [0, 0, 0]
    blocks = 0
    for p in (3, 5, 7, 11, 13):
        for H in range(2, top + 1):
            # Enumerate t using only the available length and the necessary
            # lower bound for the cost of y-R.
            allowed = [t for t in range(H)
                       if 1 + (p - 1) * (H - 1 - (p - 1) * t) > H - t]
            for t in allowed:
                blocks += 1
                length = H - t
                assert length >= (p - 1) * t + 2
                assert 3 * length > 2 * H
                assert H - (p - 1) * (length - 1) < length
                if p >= 5:
                    if (p - 1) * length <= 2 * H + p - 1:
                        assert (p, H, t) == (5, 2, 0)
                    if p + 1 + (p - 1) * t > length:
                        assert H - (p - 3) * t <= H - max(allowed)
                        if t:
                            assert H - (p - 3) * t < H - max(allowed)
                        # Only the coefficientwise two-copy case remains.
                        for q in range(2 * t + 1):
                            if 2 * p + q <= 2 * (H - 1 - (p - 1) * t):
                                assert p + 1 + (p - 1) * q // 2 < length
                short, long = H - (p - 1) * t, H + t
                for old in [-1] + allowed:
                    for left, right in {(short, long), (long, short)}:
                        add = collisions(p, H, t, old, left, right)
                        counts = [a + b for a, b in zip(counts, add)]
    return blocks, counts


if __name__ == "__main__":
    blocks, (other, unit, tight) = budget_checks(24)
    print("forced block parameters:", blocks)
    print("orientations other than plus or minus one rejected by shortness:", other)
    print("residue-one budgets:", unit, "of which tight:", tight)
