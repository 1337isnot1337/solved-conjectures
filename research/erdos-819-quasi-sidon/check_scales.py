"""Enumerate the two-role scale maps, including ambiguous smaller scales."""

from itertools import combinations, product


def images(p, g, i, j):
    powers = [pow(g, a, p) for a in range(p - 1)]
    assert len(set(powers)) == p - 1
    out = set()
    for a, c in product(range(p - 1), repeat=2):
        s = (a + c) % (p - 1)
        if not s:
            continue
        u, v = powers[a], powers[-c]
        for b, d in product(range(p), repeat=2):
            x = (i * b + j * d + u + v) % p
            y = (i * i * b + j * j * d + 2 * i * u + 2 * j * v) % p
            out.add((s, (b + d) % p, x, y, a % 2))
    assert len(out) == (p - 1) * (p - 2) * p**2
    return out


def check(p, g):
    size = 2 * (p - 1) * p**3
    for i, j, k in combinations(range(min(5, p)), 3):
        left = images(p, g, i, k)
        right = images(p, g, k, i)
        assert left.isdisjoint(right)
        assert (len(left) + len(right)) * p == (p - 2) * size
        other = images(p, g, k, j)
        assert len(left & other) * 4 * p**2 == (p - 2) * (p - 1) * size
    print(f"p={p}: two assignments and intersection counts agree")


if __name__ == "__main__":
    for prime, root in [(3, 2), (7, 3), (11, 2), (19, 2)]:
        check(prime, root)
