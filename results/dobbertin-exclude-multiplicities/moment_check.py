"""Exact fifth-degree moment on binary fields. Python 3.12+, standard library."""

from argparse import ArgumentParser


def field(m):
    q = 1 << m
    for polynomial in range(q + 1, 2 * q, 2):
        x = 1
        powers = []
        for _ in range(q - 1):
            powers.append(x)
            x <<= 1
            if x >= q:
                x ^= polynomial
            if x == 1:
                break
        if len(powers) == q - 1 and x == 1:
            break
    assert len(set(powers)) == q - 1 and 0 not in powers and x == 1
    log = {x: i for i, x in enumerate(powers)}
    phase = [0] * q
    for i, x in enumerate(powers):
        tr = sub = 0
        for j in range(m):
            k = (i << j) % (q - 1)
            if tr:
                sub ^= powers[(log[tr] + k) % (q - 1)]
            tr ^= powers[k]
        assert 0 <= tr <= 1 and 0 <= sub <= 1
        phase[x] = tr + 2 * sub
    return powers, phase


def hadamard(a):
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2 * h):
            for j in range(i, i + h):
                u, v = a[j], a[j + h]
                a[j], a[j + h] = u + v, u - v
        h *= 2


def rotate(x, y, r):
    return ((x, y), (-y, x), (-x, -y), (y, -x))[r % 4]


def compute(m):
    q, n = 1 << m, (1 << m) - 1
    powers, phase = field(m)
    signs = [1 - 2 * (p % 2) for p in phase]
    kl = [sum(signs[x ^ powers[k - i]] for i, x in enumerate(powers))
          for k in range(n)]
    k3 = [x ** 3 - 3 * q * x for x in kl]

    # One signed digit per multiplicative exponent, in a cyclic integer ring.
    width = (5 * m + 5 + 7) // 8
    size = 8 * width
    half = 1 << (size - 1)
    assert half > 11 * q ** 5
    bits = size * n
    mask = (1 << bits) - 1
    centre = (mask // ((1 << size) - 1)) * half

    def reduce(z):
        # Two folds suffice for all bounded products below.
        z = (z & mask) + (z >> bits)
        return (z & mask) + (z >> bits)

    def mul(u, v):
        a, b = u
        c, d = v
        return reduce(a*c - b*d), reduce(a*d + b*c)

    atoms = [0] * q
    for j, a in enumerate(powers):
        atoms[a] = 1 << (size * j)
    block = sum(signs[a] * atoms[a] for a in powers)
    re, im, cr, ci = [], [], [], []
    for t in range(q):
        x, y = rotate(atoms[t], 0, phase[t])
        re.append(x)
        im.append(y)
        x, y = rotate(1, 0, phase[t])
        cr.append(x)
        ci.append(y)
    for v in (re, im, cr, ci):
        hadamard(v)
    for t in range(q):
        b = re[t], im[t]
        c = cr[t] * block, ci[t] * block
        b2 = mul(b, b)
        d = mul(b2, b2)
        e = mul(b2, c)
        f = mul(c, c)
        g = tuple(x - 5*y + 5*z for x, y, z in zip(d, e, f))
        re[t], im[t] = mul(b, g)
    for v in (re, im):
        hadamard(v)
    result = [0, 0, 0]
    first = [0, 0, 0]
    for i, a in enumerate(powers):
        t = a ^ 1
        v, w = rotate(re[t], im[t], -phase[t])
        assert w % mask == 0
        packed = ((v + centre) % mask).to_bytes(width*n, "little")
        for j in range(n):
            d = int.from_bytes(packed[width*j:width*(j+1)], "little") - half
            assert d % q == 0 and abs(d) <= 11*q**5
            z = signs[a] * (d // q)
            result[i % 3] += z * k3[j-i]
            first[i % 3] += z * kl[j-i]
    gauss = (-1)**(m//2 + 1) * (1 << (m//2))
    assert first[1] == first[2] and result[1] == result[2]
    assert first[0] - first[1] == q + 1 - gauss*q*q
    moment = result[0] - result[1]
    assert moment == q**4 + q**3 + 1
    return q, first[0] - first[1], moment


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("m", type=int, nargs="*", default=[2, 4, 6, 8, 10])
    print("q first third_adams")
    for m in parser.parse_args().m:
        assert m >= 2 and not m % 2
        print(*compute(m), flush=True)
