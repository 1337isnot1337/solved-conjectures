"""Check finite congruence and counting identities in witness-product-mixing.md."""

from collections import Counter
from itertools import combinations
from math import comb, gcd, prod


def check_simultaneous_bins() -> int:
    fixed = (5, 7, 11, 13)
    candidates = (17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
    moduli = [prime**2 for prime in fixed]
    fixed_modulus = 4 * prod(moduli)
    row_inverses = [pow(fixed_modulus // q, -1, q) for q in moduli]
    checked = 0
    for count in (1, 2, 3):
        products = [
            prod(witnesses) for witnesses in combinations(candidates, 2 * count)
        ]
        assert len(set(products)) == len(products) == comb(len(candidates), 2 * count)
        assert len(products) * (2 * count) ** (2 * count) >= len(candidates) ** (2 * count)
        cap = max(candidates) ** (2 * count)
        for rows in combinations(range(len(fixed)), count):
            modulus = prod(moduli[row] for row in rows)
            assert modulus <= cap
            for h in (1, 2, 5, 11, 12, 83):
                if any(h % fixed[row] == 0 for row in rows):
                    continue
                for bins in (7, 13, 23):
                    counts_by_row = []
                    for row in rows:
                        q = moduli[row]
                        phase_bins = Counter(
                            bins * (h * row_inverses[row] * pow(u, -2, q) % q) // q
                            for u in range(q)
                            if gcd(u, q) == 1
                        )
                        assert all(number * bins <= 4 * q for number in phase_bins.values())
                        counts_by_row.append(phase_bins)
                    observed = Counter()
                    for u in products:
                        full_modulus = fixed_modulus * u**2
                        signature = []
                        for row in rows:
                            q = moduli[row]
                            crt_inverse = pow(full_modulus // q, -1, q)
                            phase = h * crt_inverse % q
                            signature.append(bins * phase // q)
                        observed[tuple(signature)] += 1
                    for bin_indices, actual in observed.items():
                        allowed_classes = prod(
                            counts[index] for counts, index in zip(counts_by_row, bin_indices)
                        )
                        assert actual <= allowed_classes * (cap // modulus + 1)
                        assert actual * bins**count <= 2 * 4**count * cap
                        checked += 1
    return checked


def check_heavy_bin_count() -> int:
    checked = 0
    for rows in (100, 250, 500):
        for numerator, denominator in ((1, 4), (1, 5), (3, 20)):
            heavy = numerator * rows // (2 * denominator)
            for sample in range(1, heavy // 2 + 1):
                assert (
                    comb(rows, sample) * numerator**sample
                    <= comb(heavy, sample) * (4 * denominator) ** sample
                )
                checked += 1
    return checked


if __name__ == "__main__":
    print(f"{check_simultaneous_bins():,} congruence and product-count checks passed")
    print(f"{check_heavy_bin_count():,} heavy-bin counting inequalities passed")
