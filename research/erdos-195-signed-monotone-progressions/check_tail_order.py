"""Finite arithmetic checks for TAIL-ORDER.md. All coordinates are doubled."""

from itertools import product


def reflection_classes(x, first_bit, second_bit, third_bit):
    # x is in U at the root. Choose the child U_+(F) at spacing four.
    target = (x + 2) % 4 + 4 * first_bit
    r = (2 * x - target) % 8
    assert (x - r) % 4 == 2
    assert (3 * x - 2 * r) % 4 == x % 4
    assert (3 * r - 2 * x) % 4 == r % 4
    c = (2 * r - x) % 16
    assert c % 4 == x % 4
    # -t is in U_-(C). Choose U_-(F_-(C)) opposite it in C.
    neg_t = c + 16 * second_bit
    target = (neg_t + 16) % 32 + 32 * third_bit
    neg_s = (2 * neg_t - target) % 64
    assert (neg_s - neg_t) % 32 == 16
    assert (3 * neg_t - 2 * neg_s) % 32 == neg_t % 32
    b = 2 * neg_s - neg_t
    assert b % 32 == neg_t % 32
    assert (3 * neg_s - 2 * neg_t) % 16 == c
    # V is fixed, and lifting -s one level toggles the child of V.
    v = b % 128
    assert {(2 * y - neg_t) % 256 for y in (neg_s, neg_s + 64)} == {v, v + 128}
    for a, b in ((v, v + 128), (v + 128, v)):
        assert (2 * a - b) % 256 == b
        assert (3 * a - 2 * b) % 256 == a
        assert (2 * b - a) % 256 == a
        assert (3 * b - 2 * a) % 256 == b


def slack(m):
    # These inequalities are affine in m. Check both the constant and slope.
    bound = 8 * (5 * m + 1)
    x = 10**6 * (m + 1)
    return (
        x - 512 * (5 * m + 1),
        x - 4096 * (5 * m + 1),
        x - 1024 * (9 * m + 1),
        15 * x - 16 * 8 * bound,  # 2X - r > X + 8B
        55 * x - 64 * 64 * bound,  # 2t - s > X + 64B
        x - 32 * bound,
    )


if __name__ == "__main__":
    count = 0
    for x in range(1, 257, 2):
        for bits in product(range(2), repeat=3):
            reflection_classes(x, *bits)
            count += 1
    assert all(0 < a <= b for a, b in zip(slack(0), slack(1)))
    print(count, "root and reflection choices, both lifts, affine bounds passed")
