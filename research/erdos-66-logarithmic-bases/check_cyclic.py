"""Compare ordinary set counts with the digit argument for every cyclic sum."""

from collections import Counter
from itertools import product


def check(p, k, L):
    s, m = L**2, p**2 * L**2
    shifts = [(c // L) ** 2 for c in range(s)]
    chi = [-1] * p
    for x in range(1, p):
        chi[x * x % p] = 1
    chi[0] = 0

    def imbalance(t):
        groups = Counter()
        for i, j in product(range(1, k + 1), repeat=2):
            groups[i + j] += chi[(t + i) * (t + j) % p]
        return sum(map(abs, groups.values()))

    t = min(range((p - 1) // 2 - k + 1), key=imbalance)
    slopes = range(t + 1, t + k + 1)
    E = {(x, x * x * pow(d, -1, p) % p) for x in range(1, p) for d in slopes}
    A = {x + p * c + p * s * ((y + shifts[c]) % p)
         for x, y in E for c in range(s)}
    assert len(A) == k * (p - 1) * s
    direct = Counter((x + y) % m for x, y in product(A, repeat=2))

    # Split the field counts by the carry in the first coordinate.
    field = Counter(((x + y) % p, (u + v) % p, (x + y) // p)
                    for (x, u), (y, v) in product(E, repeat=2))
    for a, b in product(range(p), repeat=2):
        theory = k * k + sum(chi[i * j % p] * chi[((i + j) * b - a * a) % p]
                             for i, j in product(slopes, repeat=2))
        # Remove all labelled solutions with x or y zero.
        theory -= k * k if a == b == 0 else 2 * k * ((a, b) in E)
        assert theory == field[a, b, 0] + field[a, b, 1]
        if a or b:
            assert abs(theory - k * k) <= imbalance(t) + 2 * k
        else:
            assert not theory

    worst = 0
    for n in range(m):
        a, h, b = n % p, n // p % s, n // (p * s)
        total = missing = boundary = 0
        for c in range(s):
            c0 = (h - c) % s
            good = c0 % L != 0
            boundary += not good
            z = (b - shifts[c] - shifts[c0] - (c + c0) // s) % p
            missing += good and a == z == 0
            for delta in (0, 1):
                partner = (h - c - delta) % s
                eta = (c + partner + delta) // s
                value = (b - shifts[c] - shifts[partner] - eta) % p
                if good:
                    assert value == z
                total += field[a, value, delta]
        assert total == direct[n]
        assert boundary == L and missing <= 4 * L
        worst = max(worst, missing)
    print(p, k, L, t, m, len(A), min(direct[n] for n in range(m)),
          max(direct.values()), worst)


if __name__ == "__main__":
    print("p k L t modulus size min max worst_missing")
    for example in [(7, 2, 2), (17, 3, 3), (23, 5, 2), (31, 4, 4), (43, 5, 3)]:
        check(*example)
