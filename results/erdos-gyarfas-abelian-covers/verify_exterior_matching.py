#!/usr/bin/env python3
"""Finite sanity replay for the explicit separating-exterior construction."""
from itertools import product


def verify() -> int:
    cases = 0
    for r in range(1, 10):
        modulus = 2 * r + 1
        parity_profiles = [
            [(mask >> i) & 1 for i in range(r)]
            for mask in range(0, 1 << r, max(1, (1 << r) // 14))
        ]
        for n, f in product(range(r, 23), range(r, 23, 2)):
            bound = n + f + 8 * r + 1
            threshold = 2 * modulus**2 * bound
            power = 1 << threshold.bit_length()
            assert threshold < power <= 2 * threshold
            for internal in range(f - r + 1):
                for parity in parity_profiles:
                    if (sum(parity) - internal) % 2:
                        continue
                    lengths = [
                        2 * ((power + modulus * (1 - p)) // (2 * modulus)) + p
                        for p in parity[:-1]
                    ]
                    lengths.append(power - 2 * r - internal - sum(lengths))
                    assert all(length > 0 and length % 2 == p
                               for length, p in zip(lengths, parity))
                    assert sum(lengths) + 2 * r + internal == power
                    for mask in range(1, (1 << r) - 1):
                        total = sum(length for i, length in enumerate(lengths)
                                    if mask & (1 << i))
                        pairs = mask.bit_count()
                        low, high = total + 2 * pairs, total + n + pairs
                        assert 1 << (low - 1).bit_length() > high
                    for old_internal in range(n - r + 1):
                        x = sum(lengths) + 2 * r + old_internal
                        assert (x & (x - 1) == 0) == (old_internal == internal)
                    cases += 1
    return cases


if __name__ == "__main__":
    print(f"Checked {verify():,} separating-exterior profiles.")
