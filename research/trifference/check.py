"""Small independent checks of the projection and weighted moment bounds."""

from collections import Counter
from itertools import combinations, product


def norm_sq(z):
    return int(z.real)**2 + int(z.imag)**2


def check(code):
    verify(code, dict.fromkeys(code, 1))
    verify(code, {x: (i+1) * 1j**i for i, x in enumerate(code)})


def verify(code, weights):
    n = len(code[0])
    assert all(any(len(set(t)) == 3 for t in zip(*triple))
               for triple in combinations(code, 3))
    mass = sum(map(norm_sq, weights.values()))
    pairs = [(x, y) for x in code for y in code if x != y]
    moment = 0
    for v in product(range(4), repeat=n):
        fourier = sum(weights[x] * (-1) ** sum(a != b and b != 0 for a, b in zip(x, v))
                      for x in code)
        moment += (1 << v.count(0)) * norm_sq(fourier)**2

    projection_sum = 0
    for mask in range(1 << n):
        kept = [i for i in range(n) if mask & (1 << i)]
        k = n - len(kept)
        sums = Counter()
        vertices = {}
        collisions = 0
        for x, y in pairs:
            v = tuple(x[i] ^ y[i] for i in kept)
            vertices.setdefault(v, set()).add(x)
            sums[v] += weights[x] * weights[y]
            if not any(v):
                collisions += int(abs(weights[x])) * int(abs(weights[y]))
        assert all(len(group) <= 2 ** (k + 1) for group in vertices.values())
        zero = (0,) * len(kept)
        assert sum(map(norm_sq, sums.values())) <= 2 ** (k + 1) * mass * (mass + collisions)
        sums[zero] += sum(a*a for a in weights.values())
        projection_sum += 4 ** len(kept) * sum(map(norm_sq, sums.values()))
    assert projection_sum == moment
    assert moment <= 9 * 6 ** n * mass ** 2


if __name__ == "__main__":
    count = 0
    for length in (1, 2):
        words = list(product((1, 2, 3), repeat=length))
        for m in range(1, len(words) + 1):
            for subset in combinations(words, m):
                if all(any(len(set(t)) == 3 for t in zip(*triple))
                       for triple in combinations(subset, 3)):
                    check(subset)
                    count += 1
    tetra = [(1+a, 1+b, 1+(a+b) % 3, 1+(a-b) % 3)
             for a, b in product(range(3), repeat=2)]
    check(tetra)
    check([x + (1,) for x in tetra])
    print(f"Checked {count} nonempty codes of lengths one and two, "
          "the tetracode and its constant extension with two weight systems.")
