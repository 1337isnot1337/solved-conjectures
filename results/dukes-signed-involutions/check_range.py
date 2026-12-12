"""Exact initial range for the signed-profile induction. Python 3.12+, standard library."""

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

LAST = 511


def layer(n, delta, old, same, opposite):
    """Length coefficients. old is at n-2; same and opposite are at n-1.

    In type B there is no sign restriction, so same and opposite agree.
    delta = 1 gives the two type D sectors.
    """
    size = n * (n - delta) + 1
    shift = 2 * n - 1 - delta
    width = 2 * n - 2 - delta
    a = same + [0] * (size - len(same))
    b = [0] * shift + opposite
    c = [0] + old + [0] * (size - 1 - len(old))
    assert len(b) == size
    out = [0] * size
    for parity in (0, 1):
        acc = 0
        for i in range(parity, size, 2):
            acc += c[i]
            if i >= 2 * width:
                acc -= c[i - 2 * width]
            x = a[i] + b[i] + acc
            if delta and i >= 2 * n - 4:
                x += c[i - (2 * n - 4)]
            out[i] = x
    return out


def check(n, delta, coeff, parity):
    """Check weak unimodality and all noncentral first-difference signs."""
    last = n * (n - delta)
    falling = False
    unimodal = True
    centered = True
    for i in range(parity + 2, last + 1, 2):
        x, y = coeff[i - 2], coeff[i]
        if x > y:
            falling = True
            if 2 * (i - 1) < last:
                centered = False
        elif x < y:
            if falling:
                unimodal = False
            if 2 * (i - 1) > last:
                centered = False
    assert unimodal == (not (delta == 0 and parity == 0 and n == 6)), (n, delta, parity)
    if n in (LAST - 1, LAST):
        assert centered, (n, delta, parity)
    return centered


def run(delta):
    if delta:
        prev2, prev1 = ([1], [0]), ([1], [1])
    else:
        prev2, prev1 = ([1],), ([1, 1],)
    total = 0
    count = 0
    bad = []
    size2, size1 = 1, 2
    for n in range(2, LAST + 1):
        row = tuple(
            layer(n, delta, old, x, y)
            for old, x, y in zip(prev2, prev1, reversed(prev1))
        )
        size2, size1 = size1, 2 * size1 + 2 * (n - 1) * size2
        assert sum(map(sum, row)) == size1
        if n >= 4:
            for sign, z in enumerate(row):
                assert z[0] == 1 and z[-1] == 1
                total += len(z)
                for p in (0, 1):
                    count += 1
                    if not check(n, delta, z, p):
                        bad.append((n, sign, p))
        prev2, prev1 = prev1, row
        if n % 100 == 0:
            print(n, "done", flush=True)
    print("D and O" if delta else "B", count, "profiles,", total, "coefficients")
    print("Not centered (n, sector, parity):", bad)
    print(
        "Checked both initial rows for the centered induction",
        LAST - 1,
        LAST,
        flush=True,
    )


if __name__ == "__main__":
    run(0)
    run(1)
