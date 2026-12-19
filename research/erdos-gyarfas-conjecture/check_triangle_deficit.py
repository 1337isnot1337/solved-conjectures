"""Check the numerical consequences in TRIANGLE-DEFICIT.md using integers."""

from fractions import Fraction


def check_constants():
    tail = sum(Fraction(4, 2**j - 2) for j in range(5, 11)) + Fraction(8, 2**11 - 2)
    denominator = 1 + 2 * Fraction(77, 204)
    assert (1 - 2 * (Fraction(47, 204) + tail)) / denominator > Fraction(10, 1021)
    assert 2 / denominator > Fraction(11, 10)
    assert 2 * Fraction(22, 204) / denominator > Fraction(3, 25)
    assert 3 * Fraction(1021, 10) + Fraction(4, 3) < 308
    print(f"Tail upper bound {tail}")


def girth_cap(n, girth, budget):
    if n < girth:
        return 0
    if 2 * (n + 1) < 3 * girth:
        return min(1, budget)
    return budget


def rank_bound(n, s):
    # Budget after the second deletion, then after the first deletion.
    tail = 0
    for j in reversed(range(5, (2 * n - 1).bit_length())):
        p = 2**j
        tail = girth_cap(n, p // 2 + 1, tail + 4 * (n - 1) // (p - 2))
    return s + girth_cap(n, 9, tail + (3 * n - 6 * s) // 17)


def small_cases():
    cases = set()
    for d in range(7):
        for n in range(max(1, d), 1021 * d // 10 + 1):
            if (n - d) % 2:
                continue
            rank = 1 + (n - d) // 2
            for s in range(min(n // 5, (n + 7 * d) // 12) + 1):
                if rank <= rank_bound(n, s):
                    cases.add((d, n, s))
    print("Possible (deficit, order, marks) for a connected cyclic graph", sorted(cases))
    assert cases == {(5, 5, 1), (6, 6, 1), (6, 10, 2)}


if __name__ == "__main__":
    check_constants()
    small_cases()
