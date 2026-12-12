"""Exact checks for the free-port concentration and cycle ordering argument."""

from functools import cache
from itertools import permutations, product


UNITS = (1, 2, 3, 4)


def contrast_symmetries():
    # Potential coefficients at 1, -1, 2, -2 in that order; the entry at 0 is 0.
    contrasts = (
        (1, 1, -1, -1),
        (1j, -1j, 1j, -1j),
        (1j, -1j, -1j, 1j),
    )
    for index, row in enumerate(contrasts):
        assert sum(row) == 0
        assert sum(c * c.conjugate() for c in row) == 4
        assert all(sum(a * b.conjugate() for a, b in zip(row, other)) == 0
                   for other in contrasts[:index])
        assert row[0] == row[1].conjugate() and row[2] == row[3].conjugate()
        assert any(p[0] == -p[1].conjugate() and p[2] == -p[3].conjugate()
                   for p in permutations(row))


def atom_rotations():
    count = 0
    for size in range(2, 6):
        for steps in product(UNITS, repeat=size):
            if sum(steps) % 5:
                continue
            if any(sum(s for j, s in enumerate(steps) if mask & (1 << j)) % 5 == 0
                   for mask in range(1, (1 << size) - 1)):
                continue
            if size == 5:
                assert len(set(steps)) == 1
                continue
            for start in UNITS:
                for pivot in range(size):
                    rotated = steps[pivot:] + steps[:pivot]
                    if all((start + sum(rotated[:i])) % 5 for i in range(size)):
                        break
                else:
                    raise AssertionError((steps, start))
                count += 1
    return count


@cache
def path_exists(counts, start):
    if not any(counts):
        return True
    for i, count in enumerate(counts):
        end = (start + UNITS[i]) % 5
        if count and end:
            smaller = list(counts)
            smaller[i] -= 1
            if path_exists(tuple(smaller), end):
                return True
    return False


def pair_reserve_checks():
    checks = 0
    for counts in product(range(8), repeat=4):
        total = sum(s * n for s, n in zip(UNITS, counts)) % 5
        for start in UNITS:
            if (start + total) % 5 == 0:
                continue
            rest = list(counts)
            if total:
                if not rest[total - 1]:
                    continue
                rest[total - 1] -= 1
            one, two, minus_two, minus_one = rest
            if abs(one - minus_one) // 5 > min(two, minus_two):
                continue
            if abs(two - minus_two) // 5 > min(one, minus_one):
                continue
            assert path_exists(counts, start), (counts, start)
            checks += 1
    return checks


if __name__ == "__main__":
    contrast_symmetries()
    print("All three potential contrasts admit the required color permutation")
    print(f"{atom_rotations()} fixed-level atom rotations")
    print(f"{pair_reserve_checks()} endpoint and opposite-pair reserve tests")
