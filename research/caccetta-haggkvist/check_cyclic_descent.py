"""Auxiliary checks for cyclic-support-descent.md, using only Python 3."""

from itertools import combinations, product
from math import gcd


def check(k):
    length = 3 * k + 1
    indices = set(range(length))

    def run(start, size=k):
        return {(start + j) % length for j in range(size)}

    before = [run(i - k) for i in range(length)]
    after = [run(i + 1) for i in range(length)]
    intervals = [run(i, k + 1) for i in range(length)]
    assert gcd(k, length) == 1
    for i, j in product(range(length), repeat=2):
        if not before[i] & after[j]:
            assert (j - i) % length in {length - 1, *range(k + 1)}
            if j == (i - 1) % length:
                assert i in after[j] and i not in before[j]
        assert before[i] == after[(i - k - 1) % length]

    candidates = placed = 0
    for mask in range(1, 1 << length):
        hit = {i for i in indices if mask & (1 << i)}
        full = set().union(*(before[i] for i in hit))
        # Every group in full but outside hit contributes a whole unit to F minus B.
        required = len(full - hit)
        if required > len(hit) or 2 * required > length:
            continue
        candidates += 1
        # Allow all partially occupied groups to meet C unless forced full.
        possible = indices - full
        if required == len(hit):
            possible -= hit
        if 2 * required == length:
            possible.clear()
        assert any(possible <= block for block in intervals)
        if any(j not in before[i] | after[i] for i, j in combinations(hit, 2)):
            continue
        slots = [i for i in indices if before[i] <= hit <= before[i] | {i}]
        assert len(slots) == 1
        i = slots[0]
        assert after[i].isdisjoint(hit | full)
        assert possible <= after[i] | {i}
        if i not in hit:
            assert i not in full and required == len(hit)
        placed += 1
    assert placed == 2 * length

    # Verify the linear identity after multiplication by three on a basis.
    for j in indices:
        sizes = [int(i == j) for i in range(length)]
        d = [sum(sizes) - 3 * sum(sizes[h] for h in after[i]) for i in range(length)]
        assert sum(d) == sum(sizes)
        for i in indices:
            assert 3 * sizes[i] == d[(i-k-1) % length] + d[i] + d[(i+k) % length]
    print(f"k={k}: {candidates} mass-compatible footprints, {placed} placements")


if __name__ == "__main__":
    for k in range(1, 5):
        check(k)
