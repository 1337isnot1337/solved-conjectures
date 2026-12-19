"""Exhaustive small tests for finite-obstruction.md. Run with Python 3."""
from itertools import combinations, product
from math import prod


def add(x, y, moduli):
    return tuple((a + b) % q for a, b, q in zip(x, y, moduli, strict=True))


def masks(n):
    return product(range(2), repeat=n)


def digit_checks():
    cases = 0
    for m in range(2, 7):
        for n in (2, 4):
            for v in product(range(m), repeat=n):
                for mask in masks(n):
                    h = sum(mask)
                    gain = sum((a - b) % m for a, b in zip(v, mask)) - sum(v)
                    zeros = sum(b for a, b in zip(v, mask) if a == 0)
                    assert gain == m * zeros - h
                    gain2 = sum((-a + b) % m - (-a) % m for a, b in zip(v, mask))
                    assert gain2 <= h
                    cases += 1
    return cases


def parity_checks():
    cases = 0
    moduli = (3, 3)
    H = set(product(range(3), repeat=2))
    zero = (0, 0)
    axes = {v for v in H if 0 in v}
    others = sorted(H - axes)
    for m in masks(len(others)):
        B = axes | {v for v, bit in zip(others, m) if bit}
        labels = sorted(B) * 2 + [zero] * (2 * len(B) + 4)
        N, T = len(labels), len(labels) - 3
        layers = [{zero}] + [set() for _ in labels]
        for j, v in enumerate(labels):
            for k in reversed(range(j + 1)):
                layers[k + 1].update(add(x, v, moduli) for x in layers[k])
        assert all(layer == H for layer in layers[2:-2])
        w, = layers[-1]
        extra = [{zero}, B, {add(w, (-a, -b), moduli) for a, b in B}, {w}]
        for t in range(T):
            for v in H:
                got = {k % 2 for k in range(t, N + 1, T) if v in layers[k]}
                want = {(t + T if t < 2 else t) % 2}
                if t < 4 and v in extra[t]:
                    want = {0, 1}
                assert got == want
                cases += 1
    return cases


def transfer_checks(q, start, ends, R):
    assert R & (R - 1) == 0 and len(start) + len(ends) < R
    strides = [prod(a * R for a in q[:j]) for j in range(len(q))]
    D = prod(a * R for a in q)

    def encode(v):
        return sum(a * b for a, b in zip(v, strides, strict=True))

    raw = [encode(v) for v in start]
    raw += [a * s * (1 << bit) for a, s in zip(q, strides)
            for bit in range(R.bit_length() - 1)]
    c = [encode(v) for v in ends]
    assert len(set(c)) == len(c) and all(0 < x < D for x in raw + c)
    original = {(0,) * len(q)}
    for v in start:
        original |= {add(u, v, q) for u in original}
    cyclic = {0}
    for a in raw:
        cyclic |= {(x + a) % D for x in cyclic}

    # Distinct positive lifts, followed by enough binary multiples.
    lifts = [w + (i + 1) * D for i, w in enumerate(raw)]
    F, n = sum(lifts), len(ends)
    p = (2 * (F // D + n)).bit_length() + 1
    L = ((1 << p) - 1) * D
    first = sorted(lifts + [D << i for i in range(p)])
    assert len(set(first)) == len(first) and max(first) < L
    bits = 1
    for a in first:
        bits |= bits << a
    count_guard = count_integer = 0
    b = len(start) + len(ends)
    for l in range(n + 1):
        for h in range(l + 1):
            expected, residues = set(), set()
            for chosen in combinations(range(l), h):
                shift = (0,) * len(q)
                for i in chosen:
                    shift = add(shift, ends[i], q)
                expected.update(add(u, shift, q) for u in original)
                jump = sum(c[i] for i in chosen)
                residues.update((x + jump) % D for x in cyclic)
            for z in range(D):
                digits = tuple(z // s % (a * R) for s, a in zip(strides, q))
                if all(t // a >= b for a, t in zip(q, digits)):
                    v = tuple(t % a for a, t in zip(q, digits))
                    assert (z in residues) == (v in expected)
                    count_guard += 1
            # Compare every position in the interior by a single bitset.
            span = L - F - n * D
            period = sum(1 << ((z - F) % D) for z in residues)
            reps = (span + D - 1) // D
            check = period * (((1 << (D * reps)) - 1) // ((1 << D) - 1))
            assert ((bits >> (h * L + F + n * D)) ^ check) & ((1 << span) - 1) == 0
            count_integer += span
        if l < n:
            bits |= bits << (L + c[l])
    return count_guard, count_integer


if __name__ == "__main__":
    print("digit and mask cases", digit_checks())
    print("parity cases", parity_checks())
    passed = [
        transfer_checks((2, 3), [(1, 0), (1, 1), (1, 1)], [(0, 1), (0, 2)], 8),
        transfer_checks((3, 2), [(0, 1), (1, 1)], [(1, 0), (2, 0), (2, 1)], 8),
        transfer_checks((2, 2, 2), [(1, 1, 1)], [(0, 1, 0), (0, 0, 1)], 4),
    ]
    print("guarded cyclic positions", sum(x for x, y in passed))
    print("integer positions", sum(y for x, y in passed))
