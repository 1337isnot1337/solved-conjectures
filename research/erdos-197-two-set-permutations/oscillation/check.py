"""Finite checks of the affine identities in density.md and balanced.md."""

from itertools import product


def orders(q):
    if q == 1:
        return [(0,)]
    half = orders(q // 2)
    return [
        tuple(i for pair in zip(even, odd) for i in pair)
        for left, right in product(half, repeat=2)
        for even, odd in (
            (left, [z + q // 2 for z in right]),
            ([z + q // 2 for z in left], right),
        )
    ]


def check():
    q = 8
    ranks = orders(q)
    assert len(set(ranks)) == 128
    direct = reverse = 0
    for red, blue in product(ranks, repeat=2):
        pair = next(
            ((r, s) for r, s in product(range(q), repeat=2)
             if red[r] < red[s] and blue[r] < blue[s]),
            None,
        )
        if pair is not None:
            r, s = pair
            a = (2 * r - s) % q + q
            b = a + 4 * q
            h = (b - a) // 2
            z = 2 * r - a
            assert z == 2 * (r + h) - b and z % q == s
            direct += 1
        else:
            assert all(a + b == q - 1 for a, b in zip(red, blue))
            l, r, s = (red.index(i) for i in (1, 3, 6))
            a = (2 * r - s) % q + q
            b1 = (2 * s - r) % q + q
            b = (2 * r - l) % q + 5 * q
            a1 = (2 * a + b1 - 2 * b) % (8 * q) + 8 * q
            h = (2 * b + a1 - 2 * a - b1) // 4
            z, zp = 2 * r - a, 2 * (r + h) - b
            assert z % q == s and zp % q == l
            w = 2 * z - b1
            assert w == 2 * zp - a1 and w % q == r
            assert red[r] < red[s] and blue[r] < blue[l]
            assert blue[s] < blue[r] and red[l] < red[r]
            reverse += 1
        assert h > 0 and h % (2 * q) == 0

    lifts = 0
    for red in ranks:
        r = red.index(3)
        for n in range(2 * q):
            s = n % q
            if red[s] <= 5:
                t = red.index(7)
                a, ap = (2 * s - t) % (2 * q), (2 * r - t) % (2 * q)
                b = (ap - a) // 2
                assert 2 * n - a == 2 * (n + b) - ap
                assert (2 * n - a) % q == t
                assert red[t] > max(red[s], red[r]) + 1
            else:
                t = red.index(0)
                a, ap = (2 * t - n) % (2 * q), (2 * t - r) % (2 * q)
                b = a - ap
                y = (n + a) // 2
                assert 2 * y - a == n and 2 * y - ap == n + b
                assert y % q == t and red[t] + 1 < min(red[s], red[r])
            assert (n + b) % q == r
            lifts += 1
    print(f"{direct} direct pairs, {reverse} reverse pairs, {lifts} transfers")


if __name__ == "__main__":
    check()
