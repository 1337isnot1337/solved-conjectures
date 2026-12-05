"""Check the deleted block modules and the branch polynomial of Lehmer's example."""

from collections import deque
from itertools import product

from sympy import Poly, symbols


def binary_rank(vectors):
    pivots = {}
    for vector in vectors:
        while vector:
            top = vector.bit_length() - 1
            if top not in pivots:
                pivots[top] = vector
                break
            vector ^= pivots[top]
    return len(pivots)


def canonical(bits, size):
    if size % 2 == 0 and (bits >> (size - 1)) & 1:
        return bits ^ ((1 << size) - 1)
    return bits


def local_cycles(bits, size):
    for i in range(size - 2):
        triple = (bits >> i) & 7
        rotated = ((triple << 1) & 7) | (triple >> 2)
        yield canonical(bits ^ ((triple ^ rotated) << i), size)


def check_blocks(size, count):
    words = {canonical(bits, size) for bits in range(1 << size) if bits.bit_count() % 2 == 0}
    dimension = count * (size - 1 - int(size % 2 == 0))
    remaining = set(product(words, repeat=count))
    remaining.remove((0,) * count)
    tested = 0
    while remaining:
        initial = remaining.pop()
        orbit = [initial]
        queue = deque([initial])
        while queue:
            current = queue.popleft()
            images = [current[1:] + current[:1]]
            for block in range(count):
                for new in local_cycles(current[block], size):
                    images.append(current[:block] + (new,) + current[block + 1:])
            for image in images:
                if image in remaining:
                    remaining.remove(image)
                    orbit.append(image)
                    queue.append(image)
        encoded = [sum(w << (size * i) for i, w in enumerate(vector)) for vector in orbit]
        assert binary_rank(encoded) == dimension
        tested += len(orbit)
    assert tested + 1 == 1 << dimension
    return tested


def check_quintic():
    x = symbols("x")
    q = x**5 + x**4 - 5*x**3 - 5*x**2 + 4*x + 3
    lehmer = x**10 + x**9 - x**7 - x**6 - x**5 - x**4 - x**3 + x + 1
    assert (x**5 * q.subs(x, x + 1/x) - lehmer).expand() == 0
    assert Poly(q, x, modulus=2).is_irreducible
    quad = Poly(x**2 + 3*x + 4, x, modulus=5)
    cubic = Poly(x**3 + 3*x**2 + 2*x + 2, x, modulus=5)
    assert quad.is_irreducible and cubic.is_irreducible
    assert quad * cubic == Poly(q, x, modulus=5)


if __name__ == "__main__":
    tested = sum(check_blocks(size, count) for size in range(5, 9) for count in (1, 2))
    print(f"{tested} nonzero block vectors generate the indicated modules.")
    check_quintic()
    print("Lehmer's reciprocal trace lift and both unramified cycle types passed.")
