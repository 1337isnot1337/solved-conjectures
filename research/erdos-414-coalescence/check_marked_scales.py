"""Exact joint identities for square and nonsquare rows of a marked tree."""

from math import gcd, isqrt, prod

from check_tree_scales import scaled_divisor_count


PAIRS = (
    ((53, 59, 271, 467), (67, 113, 167, 313)),
    ((61, 83, 263, 359), (71, 73, 149, 619)),
    ((79, 97, 257, 379), (101, 109, 151, 449)),
)
SQUARE_TARGETS = (1, 3, 5)
OTHER_TARGETS = (4, 2, 3)


def balance(primes, square):
    if not square:
        return {p: 2 * k - 1 for k, p in enumerate(primes, start=len(primes))}
    groups = [primes] if len(primes) % 2 else [primes[:1], primes[1:]]
    result = {}
    for group in groups:
        assert len(group) % 2
        for i, p in enumerate(group):
            result[p] = len(group) + 2 * i - 1
    return result


def main():
    supports = [p for a, b in PAIRS for p in a + b]
    assert len(supports) == len(set(supports))
    assert all(all(p % k for k in range(2, isqrt(p) + 1)) for p in supports)
    assert all(prod(b) == prod(a) + 2 for a, b in PAIRS)
    baseline = prod(prod(a) for a, _ in PAIRS)
    scales = []
    square_exponents = {3: 0}
    ordinary_exponents = {3: 0}
    for (a, b), t, other in zip(PAIRS, SQUARE_TARGETS, OTHER_TARGETS, strict=True):
        epsilon = (len(b) - len(a) + (t - 1) // 2) % 2
        scale = 3**epsilon * (baseline // prod(a)) * prod(b)
        scales.append(scale)
        for exponents, target, square in (
            (square_exponents, t, True), (ordinary_exponents, other, False)
        ):
            for p in b[:2]:
                exponents[p] = prod(a) - 1
            if epsilon:
                exponents[b[2]] = 0
            exponents.update(balance(b[2 + epsilon:], square))
            count = (target - 1) // 2 if square else target - 1
            for i, p in enumerate(a[:count]):
                exponents[p] = 2 * i if square else 2 * i + 1
            exponents.update(balance(a[count:], square))
    assert all(v % 2 == 0 for v in square_exponents.values())
    for exponents, targets in (
        (square_exponents, SQUARE_TARGETS), (ordinary_exponents, OTHER_TARGETS)
    ):
        base, rem = divmod(scaled_divisor_count(exponents, baseline), baseline**2)
        assert rem == 0 and gcd(base, prod(supports)) == 1
        for scale, target in zip(scales, targets, strict=True):
            assert target * scaled_divisor_count(exponents, scale) == base * scale**2
    print("All six joint scale identities passed, including both choices of the factor 3.")


if __name__ == "__main__":
    main()
