"""Check the fixed arithmetic in the two applications of Iwaniec's theorem."""

from math import gcd, isqrt, prod


def simple_root(target, prime, exponent):
    root = next(r for r in range(1, prime) if (r * r - target) % prime == 0)
    modulus = prime
    for _ in range(1, exponent):
        digit = (target - root * root) // modulus * pow(2 * root, -1, prime)
        root += modulus * (digit % prime)
        modulus *= prime
    assert (root * root - target) % modulus == 0
    return root, modulus


def check(factors, u, v, d, even, deficits):
    g = prod(p**a for p, a in factors.items())
    assert isqrt(d)**2 != d
    for scale, multiplicity, deficit in zip((u, v), (2, 4), deficits):
        # Both scales are primes already dividing g.
        divisor_count = prod(a + 1 + 2 * (p == scale) for p, a in factors.items())
        assert multiplicity * divisor_count == d * scale**2 == deficit

    residues = [(8, 16), (0, 5)] if even else [(1, 2)]
    for p, exponent in factors.items():
        if even and p in (2, 5):
            continue
        residues.append(simple_root(d + g, p, exponent + 1))

    x0, step = 0, 1
    for root, modulus in residues:
        x0 += step * ((root - x0) * pow(step, -1, modulus) % modulus)
        step *= modulus
    period = 4 * g * prod(set(factors) | {2})
    assert period % step == 0
    for t in range(8):
        x = x0 + period * t
        Q, remainder = divmod(x*x - d, g)
        assert remainder == 0 and Q % 4 == 3 and gcd(Q, g*u*v) == 1
        assert (x % 2 == 0) == even
        assert g*u*u*Q + deficits[0] == (u*x)**2
        assert g*v*v*Q + deficits[1] == (v*x)**2
    a, b, c = period**2 // g, 2 * period * x0 // g, (x0*x0 - d) // g
    assert gcd(gcd(a, b), c) == 1
    assert b*b - 4*a*c == 4*(period//g)**2*d
    print(f"g={g}, x0={x0}, M={period}, deficits={deficits}: passed")


if __name__ == "__main__":
    check({2: 5, 3: 3, 5: 1, 13: 4}, 2, 3, 160, True, (640, 1440))
    check({3: 9, 5: 2, 11: 16}, 3, 5, 136, False, (1224, 3400))
