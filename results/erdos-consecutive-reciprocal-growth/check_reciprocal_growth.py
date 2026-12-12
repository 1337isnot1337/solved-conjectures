"""Finite checks for the construction with symmetric repairs. Python 3.10+."""

from itertools import accumulate, combinations


def blocks(values):
    """Return all (start, end, sum) triples, with the end excluded."""
    for i in range(len(values)):
        total = 0
        for j in range(i, len(values)):
            total += values[j]
            yield i, j + 1, total


def repair(left, cells, forbidden):
    """Take 'cells' terms from [left, left + 4*cells) avoiding forbidden."""
    assert cells > 0 and cells & (cells - 1) == 0
    assert 2 * len(forbidden) <= cells
    if not forbidden:
        return list(range(left + 1, left + 4 * cells, 4))
    center = left + 2 * cells - 1
    a = {x for x in forbidden if x <= center}
    b = forbidden - a
    if 4 * max(len(a), len(b)) <= cells:
        return (repair(left, cells // 2, a)
                + repair(center + 1, cells // 2, b))
    pairs = []
    for d in range(1, 2 * cells):
        if center - d not in forbidden and center + d not in forbidden:
            pairs.extend([center - d, center + d])
            if len(pairs) == cells:
                return sorted(pairs)
    raise AssertionError("Not enough pairs")


def check_repairs():
    cases = windows = 0
    for cells in (1, 2, 4, 8):
        base = list(range(1, 4 * cells, 4))
        reference = list(accumulate(base, initial=0))
        for size in range(cells // 2 + 1):
            for bad in combinations(range(4 * cells), size):
                got = repair(0, cells, set(bad))
                assert len(got) == cells and got == sorted(set(got))
                assert 0 <= got[0] <= got[-1] < 4 * cells
                assert set(bad).isdisjoint(got) and sum(got) == sum(base)
                exceptional = {i for i, s in enumerate(accumulate(got, initial=0))
                               if s != reference[i]}
                assert len(exceptional) <= 4 * size
                failures = [0] * (cells + 1)
                for i, j, n in blocks(got):
                    windows += 1
                    if i not in exceptional and j not in exceptional:
                        assert n == sum(base[i:j])
                    if (2 * n) % (j - i):
                        failures[j - i] += 1
                assert max(failures) <= 2 * len(exceptional)
                cases += 1
    return cases, windows


def check_stages():
    cases = 0
    for count in range(4):
        for prefix in combinations(range(1, 12), count):
            if any(j - i >= 2 and n in prefix for i, j, n in blocks(prefix)):
                continue
            values = list(prefix)
            for m in (64, 256, 1024):
                marks = list(accumulate(values, initial=0))
                old_sums = {b - a for a, b in combinations(marks, 2)}
                middle = 3 * m // 2
                u = next(x for x in range(m, middle) if x not in old_sums)
                bad = old_sums | {u + marks[-1] - a for a in marks[:-1]}
                values.append(u)
                values.extend(repair(middle, m // 8,
                                     {x for x in bad if middle <= x < 2 * m}))
            chosen = set(values)
            assert values == sorted(chosen)
            assert all(j - i == 1 or n not in chosen for i, j, n in blocks(values))
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cases, windows = check_repairs()
    print("Forbidden sets", cases)
    print("Consecutive windows", windows)
    print("Admissible prefix extensions", check_stages())
