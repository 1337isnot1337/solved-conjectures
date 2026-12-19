"""Check the numerical slack and small discrete examples in EXPLICIT-GAP.md."""

from fractions import Fraction as Q
from itertools import combinations, product


def arithmetic():
    # All ratios with a square root use upper bounds and squared comparisons.
    lam = Q(1, 10**28)
    u = 2 * lam
    v = Q(2, 10**13)
    eta = Q(1, 80000)
    gamma = 1004 * eta
    assert (v - lam) ** 2 >= 144 * u and v > lam
    assert (eta / 2) ** 2 >= 144 * v and v > u
    for error in (u, v):
        assert error <= Q(1, 10**6)
        assert 2 + 6 / (1 - error) <= 9
    # 3 sqrt(15) < 11.7, leaving 0.3 for the linear contributions.
    assert 9 * 15 < Q(117, 10) ** 2
    assert 397**2 * u <= Q(3, 10) ** 2
    assert 61**2 * v <= Q(3, 10) ** 2
    mesh = lam / 3
    assert mesh <= eta and Q(2, 3) + 3 * gamma < 1
    slack = Q(1, 3) - mesh - lam - 21 * gamma - 3 * mesh / 2
    assert slack > Q(69, 1000)
    print("Final normalized slack exceeds 69/1000.")


def latin_rows():
    # One exterior point really can occur with zero intersection error.
    units = [{(i, j) for j in range(3)} for i in range(3)]
    outside = {(-1, 0)}
    rows = {frozenset(a | b) for a, b in combinations(units, 2)}
    for labels in product(range(3), repeat=3):
        if sum(labels) % 3:
            continue
        marks = [{(i, j)} for i, j in enumerate(labels)]
        for k in range(3):
            row = outside.copy()
            for i in range(3):
                row |= marks[i] if i == k else units[i] - marks[i]
            rows.add(frozenset(row))
    assert len(rows) == 30 and all(len(r) == 6 for r in rows)
    assert min(len(r & s) for r, s in combinations(rows, 2)) == 3
    count = 0
    for i, j in combinations(range(3), 2):
        k = 3 - i - j
        for p in combinations(sorted(units[i] | units[j]), 3):
            p = set(p)
            q = (units[i] | units[j]) - p
            choices = [set(z) for z in combinations(sorted(units[k] | outside), 3)
                       if p | set(z) in rows and q | set(z) in rows]
            assert choices
            if p != units[i] and p != units[j]:
                assert any(outside <= z for z in choices)
            count += 1
    print(f"Checked {len(rows)} rows and {count} oriented splits on three triples.")


def disjoint_isometries():
    # For t = 6 and b = 2/6, enumerate every distance-preserving assignment
    # with disjoint images. Stop a branch as soon as one distance changes.
    inputs = [set(p) for p in combinations(range(6), 2)]

    def count(images):
        k = len(images)
        if k == len(inputs):
            return 1
        return sum(count(images + [p]) for p in inputs
                   if not p & inputs[k] and all(
                       len(p & old) == len(inputs[k] & inputs[i])
                       for i, old in enumerate(images)))

    assert count([]) == 0
    print("No disjoint isometry on the 15 pairs of a six-set.")


if __name__ == "__main__":
    arithmetic()
    latin_rows()
    disjoint_isometries()
