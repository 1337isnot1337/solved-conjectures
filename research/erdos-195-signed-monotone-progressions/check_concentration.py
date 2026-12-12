"""Check the finite counting inequality and the role of the largest class."""

from collections import Counter
from itertools import product


def check_packet(level, first, target):
    modulus = 2**level
    anchors = [target + i * 2 * modulus for i in range(3)]
    values = [first + i * modulus for i in range(3)]
    c_residue = (2 * first - target) % (2 * modulus)
    d_residue = (3 * first - 2 * target) % modulus
    pairs = [(2 * x - a, 3 * x - 2 * a) for a in anchors for x in values]
    assert all(c % (2 * modulus) == c_residue for c, _ in pairs)
    assert all(d % modulus == d_residue for _, d in pairs)
    assert len({d for _, d in pairs}) == len(pairs)
    endpoints = sorted({v for pair in pairs for v in pair})
    failures = 0
    trials = 0
    for mask in range(1 << len(endpoints)):
        present = {v for i, v in enumerate(endpoints) if mask >> i & 1}
        remaining = sum(c not in present and d not in present for c, d in pairs)
        c_count = sum(v % (2 * modulus) == c_residue for v in present)
        counts = Counter(v % modulus for v in values + list(present))
        bound = 3 * c_count + remaining
        assert len(pairs) <= bound + max(counts.values())
        failures += len(pairs) > bound + counts[first % modulus]
        trials += 1
    return trials, failures


if __name__ == "__main__":
    trials = failures = 0
    for level, parity in product(range(1, 5), range(2)):
        # The nine pairs are well above the anchors and the three input values.
        first = 32 * 2**level + parity
        a = 1 - parity
        count, failed_without_max = check_packet(level, first, a)
        assert bool(failed_without_max) == (level > 1)
        trials += count
        failures += failed_without_max
    print(f"Endpoint subsets checked: {trials}")
    print(f"Failures if the largest count is replaced by the input count: {failures}")
