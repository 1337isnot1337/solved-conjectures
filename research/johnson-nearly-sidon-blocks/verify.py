"""Finite cross-checks for the construction. Run with Python 3, assertions enabled."""

from itertools import combinations, product
from math import factorial, lcm, prod


def residues(q, h, p):
    """Make the columns using CRT. Compute the padding by Lagrange interpolation."""
    labels = range(1, q + 1)
    choices = list(combinations(labels, h))
    dets = [prod(j - i for i, j in combinations(I, 2)) for I in choices]
    D = lcm(factorial(h), *dets)
    assert p % D == 1
    moduli = [p + j * D for j in range(h)]
    L = prod(moduli)
    H = 0
    # Row i of the inverse Vandermonde consists of Lagrange coefficients.
    # Changing column signs only changes the signs of entries of E.
    for I in choices:
        for i in I:
            row = [1]
            denom = 1
            for k in I:
                if k != i:
                    row = [a - k * b for a, b in zip([0] + row, row + [0])]
                    denom *= i - k
            assert D % denom == 0
            shift = [sum(c * j * x**j for j, c in enumerate(row)) * (D // denom)
                     for x in I]
            H = max(H, sum(map(abs, shift)))
    units = [(L // m) * pow(L // m, -1, m) for m in moduli]
    steps = [sum(unit * i**j for j, unit in enumerate(units)) % L for i in labels]
    return L, [{x * step % L for x in range(-H, p + H)} for step in steps]


def reflected(S, L):
    return {L - 1 - x for x in S}


def support(inputs):
    """Bit k is set exactly when k is a sum of one entry from each input."""
    bits = 1
    for S in inputs:
        new = 0
        for x in S:
            new |= bits << x
        bits = new
    return bits


def additions(q, h, p, L):
    b = (p + q - 1) // q
    scale = b**(h - 1)
    low = {b**j * x for j in range(h - 1) for x in range(b)}
    high = set(range(0, L, scale))
    ordinary = low | reflected(low, L)
    special = ordinary | high | reflected(high, L)
    assert ordinary <= special and min(special) == 0 and max(special) == L - 1
    return ordinary, special


def check_digits():
    count = 0
    for q, h, p in [(3, 2, 33), (4, 2, 103), (3, 3, 7), (4, 3, 13)]:
        L, columns = residues(q, h, p)
        for C in combinations(columns, h):
            for signs in product([1, -1], repeat=h):
                bits = support([S if sign == 1 else reflected(S, L)
                                for S, sign in zip(C, signs)])
                # Reflection adds a constant to the signed sum, harmless modulo L.
                mask = (1 << L) - 1
                covered = 0
                for j in range(h):
                    covered |= (bits >> (j * L)) & mask
                assert covered == mask
                count += 1
        ordinary, special = additions(q, h, p, L)
        assert support([ordinary] * (h - 1) + [special]) == (1 << (h * (L - 1) + 1)) - 1
    print("signed modular covers", count)
    print("full integer covers with a special point", 4)


def check_carries():
    # For nonspecial, three-color inputs test all residues and every possible
    # requested level. Use actual digit sums to choose the correction.
    q, h, p = 3, 3, 7
    L, C = residues(q, h, p)
    a = (2, 3, 4)
    m = 35
    K = 1 + h * m * max(a)**(h - 1)
    steps = [sum((K * v)**j for j in range(h)) for v in a]
    start = m // 2
    corrections = set()
    cases = 0
    for signs in product([1, -1], repeat=h):
        moves = [s * c for s, c in zip(signs, (6, -8, 3))]
        signed = [s * v for s, v in zip(signs, steps)]
        assert sum(d * c for d, c in zip(signed, moves)) == 1
        shift = signs.count(-1) * (L - 1)
        bits = support([S if sign == 1 else reflected(S, L)
                        for S, sign in zip(C, signs)])
        for t in range(h * (L - 1) + 1):
            # Try actual values rather than assuming nominal carries are possible.
            choices = [k for k in range(t % L, h * L, L) if (bits >> k) & 1]
            assert choices
            for y in choices:
                carry = (y - t) // L
                corrections.add(carry)
                target = L * start * sum(signed) + t - shift
                corrected = [start - carry * c for c in moves]
                assert all(0 <= x < m for x in corrected)
                actual = L * sum(x * d for x, d in zip(corrected, signed)) + y - shift
                assert actual == target
                cases += 1
    assert corrections == {-2, -1, 0, 1, 2}
    print("three-color signed carry corrections", cases)


def check_whole_sets():
    # Tiny fixtures test the exact equality, which does not require the
    # asymptotic size estimates. The tags need only be Sidon.
    checked = 0
    for p, m in [(11, 5), (17, 6), (23, 7)]:
        L, C = residues(2, 2, p)
        regular, special = additions(2, 2, p, L)
        steps = (1 + m, 1 + 2 * m)
        W = 1 + 2 * (m - 1) * max(steps)
        B, A = set(), set()
        for i, step in enumerate(steps):
            for x in range(m):
                d = W * i + step * x
                B.add(d)
                extra = special if min(x, m - 1 - x) < 2 else regular
                A.update(L * d + w for w in C[i] | extra)
        for add in (False, True):
            if add:
                A.update(range(L))  # fill a whole fiber to test arbitrary additions
            for sign in (1, -1):
                coarse = {a + sign * b for a in B for b in B}
                actual = {a + sign * b for a in A for b in A}
                lo = min(0, sign) * (L - 1)
                expected = {L * d + t for d in coarse for t in range(lo, lo + 2 * L - 1)}
                assert actual == expected
                assert sum(x - 1 not in actual for x in actual) <= len(coarse)
                checked += 1
    print("complete sumset and difference-set identities", checked)


if __name__ == "__main__":
    check_digits()
    check_carries()
    check_whole_sets()
