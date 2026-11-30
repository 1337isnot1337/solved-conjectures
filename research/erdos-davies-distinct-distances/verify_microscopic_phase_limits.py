"""Discrete checks of the angular folding and constant pinned laws."""

from itertools import combinations
from random import Random


def main():
    rng = Random(65707)
    for _ in range(30_000):
        modulus = rng.randrange(3, 101)
        shift = rng.randrange(modulus)
        a, b, K = (rng.randrange(-50, 51) for _ in range(3))
        d = min(shift, modulus-shift)
        p, q = (a+b*K)*shift % modulus, (a+b*K)*d % modulus
        assert min(p, modulus-p) == min(q, modulus-q)

    counts = constant = 0
    for mod in range(3, 15):
        for size in range(2, min(7, mod)+1):
            for tail in combinations(range(1, mod), size-1):
                vertices = (0,) + tail
                laws = {tuple(sorted(min((y-x) % mod, (x-y) % mod)
                                     for y in vertices)) for x in vertices}
                counts += 1
                if len(laws) != 1:
                    continue
                constant += 1
                if size <= 2:
                    continue
                gaps = [y-x for x, y in zip(vertices, vertices[1:]+(mod,))]
                assert all(gaps[i] == gaps[(i+2) % size] for i in range(size))
    print(f"30,000 exact folding checks; {counts} masks ({constant} constant laws)")


if __name__ == "__main__":
    main()
