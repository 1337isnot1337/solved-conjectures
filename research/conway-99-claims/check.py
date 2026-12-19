"""Finite checks for the rigidity theorem. No dependencies or graph search."""

from collections import Counter
from functools import lru_cache
from itertools import product


def centered(x):
    return (x + 3) % 7 - 3


def signed_rows(k=6, total=7, budget=49):
    """All multisets of nonzero entries with the required sum and squared norm."""
    if budget == 0:
        if total == 0:
            yield ()
        return
    if not k or abs(total) > budget:
        return
    for n in range(budget // (k * k) + 1):
        for plus in range(n + 1):
            rest = total - (2 * plus - n) * k
            for tail in signed_rows(k - 1, rest, budget - n * k * k):
                yield (-k,) * (n - plus) + (k,) * plus + tail


def residues(row, unit):
    return tuple(sorted(centered(unit * x) for x in row))


@lru_cache(None)
def lift_count(v):
    """Count ordered lifts of the fixed residue vector v, including all signs."""
    counts = {(0, 0): 1}
    for r in v:
        updated = Counter()
        for (total, cost), count in counts.items():
            for x in (r, r - 7 if r > 0 else r + 7):
                if cost + x * x <= 49:
                    updated[total + x, cost + x * x] += count
        counts = updated
    return counts.get((7, 49), 0)


def primitive():
    rows = list(signed_rows())
    profiles = {min(residues(row, k) for k in range(1, 7)) for row in rows}
    survivors = []
    counts = Counter()
    for v in sorted(profiles, key=lambda x: (len(x), x)):
        size = len(v)
        if sum(lift_count(residues(v, k)) for k in range(1, 7)) < size:
            continue
        counts[size] += 1
        pairs = sum(v.count(r) * v.count(-r) for r in (1, 2, 3))
        if 2 * size * (15 - size) > size + 4 * pairs:
            continue
        y = residues(v, 2)
        assert sum(y) == 0 and sum(x * x for x in y) == 14
        survivors.append((v, y))
    assert (len(rows), len(profiles), sum(counts.values())) == (531, 455, 22)
    assert counts == {3: 1, 5: 1, 6: 3, 7: 3, 8: 5, 9: 3, 10: 3, 11: 1, 14: 2}
    assert [len(v) for v, _ in survivors] == [11, 14]
    print("signed rows, scalar orbits, enough lifts:", len(rows), len(profiles), sum(counts.values()))
    for v, y in survivors:
        print("capacity survivor and centered double:", v, y)


def variance_check():
    """Compute ten times the minimum sum of squared deviations in one fiber."""
    scores = Counter()
    for counts in product(range(3), repeat=6):
        if sum(counts) != 10:
            continue
        labels = [i for i, count in enumerate(counts, 1) for _ in range(count)]
        score = 0
        for k in (1, 2, 3):
            # Representatives in a length-six interval. Translation leaves variance fixed.
            values = []
            for shift in range(7):
                x = [(k * r + shift) % 7 for r in labels]
                values.append(10 * sum(z * z for z in x) - sum(x) ** 2)
            score += min(values)
        scores[score] += 1
    assert scores == {840: 6, 854: 6, 861: 6, 875: 3}
    print("fiber scores and counts:", sorted(scores.items()))


if __name__ == "__main__":
    variance_check()
    primitive()
