"""Check the local counts and the whole order-three action space for two cube maps."""

from itertools import combinations, product


def mul(x, y):
    # 0, 1, omega, omega^2 with omega^2 = omega + 1.
    return 0 if not x * y else 1 + (x + y - 2) % 3


def scale(a, v):
    return tuple(mul(a, u) for u in v)


def plus(x, y):
    return tuple(a ^ b for a, b in zip(x, y, strict=True))


def local_counts():
    space = list(product(range(4), repeat=3))
    colors = [(1, 0), (0, 1), (1, 1)]

    def h(x):
        a, c, t = x
        return mul(a, a ^ t), mul(c, c ^ t)

    def orbit(v):
        return [scale(a, v) for a in [1, 2, 3]]

    def trace(v):
        return tuple(t >> 1 for t in v)

    lines = [orbit(v) for v in space[1:] if min(orbit(v)) == v]
    forms = {
        "proportional": (lambda a, b, c: (mul(a, b), mul(2, mul(a, b))), 12),
        "common factor, two variables": (lambda a, b, c: (mul(a, b), mul(a, a ^ mul(2, b))), 16),
        "common factor, three variables": (lambda a, b, c: (mul(a, b), mul(a, c)), 15),
        "three variables, no common factor": (lambda a, b, c: h((a, b, c)), 17),
    }
    for name, (pair, expected) in forms.items():
        split = sum(len({trace(pair(*x)) for x in line}) > 1 for line in lines)
        assert split == expected, (name, split)
        print(name, split, "split orbits in 64 inputs")

    # Test all normalized endpoints in the three-variable case, allowing
    # equal coordinate images for inputs differing in the common kernel.
    used = {}
    for z in colors:
        endpoints = [x for x in space if h(x) == z]
        for x, y in product(endpoints, repeat=2):
            if not all(any(h(plus(x, scale(b, y)))) for b in [2, 3]):
                continue
            u = plus(x, y)
            assert u[2] == 0 and u[:2] in colors + [(0, 0)]
            if any(u):
                assert h(u) != z
                used.setdefault(u, {}).setdefault(z, set()).add(x)
    assert len(used) == 3
    checks = 0
    for u, labels in used.items():
        assert len(labels) == 2
        for x, v in product(*labels.values()):
            w = plus(plus(x, v), scale(2, u))
            assert trace(h(w)) == trace(h(plus(w, u))) == (0, 0)
            checks += 1
    print("competing pairs checked", checks)


def actions(n):
    # Extend the linear operator to one new four-element-field line at a time.
    q = 1 << n

    def extend(j):
        if len(j) == q:
            yield [j[x] for x in range(q)]
            return
        u = next(i for i in range(1, q) if i not in j)
        for v in range(1, q):
            if v in j or v ^ u in j:
                continue
            pairs = [(0, 0), (u, v), (v, u ^ v), (u ^ v, u)]
            yield from extend({a ^ x: b ^ y for a, b in pairs for x, y in j.items()})

    yield from extend({0: 0})


def check_cube(n, modulus):
    q = 1 << n

    def multiply(a, b):
        c = 0
        while a:
            if a & 1:
                c ^= b
            a >>= 1
            b <<= 1
            if b >= q:
                b ^= modulus
        return c

    cube = [multiply(x, multiply(x, x)) for x in range(q)]
    assert cube.count(0) == 1 and all(cube.count(y) == 3 for y in set(cube) - {0})
    assert len({(x ^ y, cube[x] ^ cube[y])
                for x, y in combinations(range(q), 2)}) == q * (q - 1) // 2
    counts = [0] * (n + 1)
    for j in actions(n):
        basis = [0] * n
        for x, y in enumerate(j):
            assert j[y] == x ^ y
            v = cube[x] ^ cube[y]
            while v:
                k = v.bit_length() - 1
                if basis[k] == 0:
                    basis[k] = v
                    break
                v ^= basis[k]
        counts[sum(bool(b) for b in basis)] += 1
    assert sum(counts) == {4: 112, 6: 111104}[n]
    assert counts[0] and not counts[1] and bool(counts[2]) == (n == 4)
    print("cube dimension", n, "counts by dimension of the change space", counts)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    local_counts()
    check_cube(4, 0x13)
    check_cube(6, 0x43)
