"""Exact finite tests of the multiplier and Lucas steps, not asymptotic claims."""

from math import comb, prod


def valuation(n, k, p):
    """Legendre's factorial formula for the valuation of binom(n,k)."""
    b, result = n - k, 0
    while n:
        n, k, b = n // p, k // p, b // p
        result += n - k - b
    return result


def example(primes, a, length, h):
    # Fix a block of digits in every base by the Chinese remainder theorem.
    # For a > 1 the positions below the block may include a nonzero digit.
    moduli = [p ** (a + length) for p in primes]
    modulus = prod(moduli)
    total = 0
    for p, q in zip(primes, moduli, strict=True):
        value = (p if a > 1 else 0) + sum(
            (6 * p // 7) * p ** (a + j) for j in range(length)
        )
        other = modulus // q
        total += value * other * pow(other, -1, q)
    n = total % modulus
    m = prod(primes) ** a
    k = h * m
    assert 1 < k <= n // 2
    assert any(valuation(n, m, p) > 0 for p in primes)
    for p in primes:
        u = m // p**a
        assert all(n // p ** (a + j) % p == 6 * p // 7 for j in range(length))
        assert all(0 < 7 * (h * u % p**j) < 3 * p**j for j in range(1, length))
        assert 7 * h * u < 3 * p**length
        assert valuation(n, k, p) == 0
    print(f"p={primes}, a={a}, B={length}, n={n}, M={m}, h={h}, k={k}")


if __name__ == "__main__":
    for n in range(2, 100):
        for k in range(n + 1):
            for p in (2, 3, 5, 7):
                assert (valuation(n, k, p) == 0) == (comb(n, k) % p != 0)
    example((31, 47, 59), 1, 4, 58)
    example((29, 31), 2, 3, 8)
    example((19, 37), 3, 5, 16)
