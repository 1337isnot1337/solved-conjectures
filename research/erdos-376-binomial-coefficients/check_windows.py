"""Independent finite checks for the exact two-base interval lemmas."""

from itertools import product


def digit_set(p, depth):
    values = {0}
    for _ in range(depth):
        values = {p * n + d for n in values for d in range((p + 1) // 2)}
    return values


def check_differences():
    checked = 0
    for p, q in ((3, 5), (3, 7), (5, 7)):
        for i, j in product(range(5), repeat=2):
            P, Q = p**i, q**j
            if P > p * Q or Q > q * P:
                continue
            actual = {a - b for a in digit_set(p, i) for b in digit_set(q, j)}
            assert actual == set(range(-((Q - 1) // 2), (P - 1) // 2 + 1))
            checked += 1
    return checked


def small_digits(n, p):
    while n:
        n, digit = divmod(n, p)
        if digit > p // 2:
            return False
    return True


def check_translates():
    checked = 0
    for shift in range(-40, 41):
        R = 20 * (1 + abs(shift))
        Q = 1
        while Q < R:
            Q *= 5
        P = 1
        while P < Q:
            P *= 3
        if 4 * P > 9 * Q:
            P, Q = 3 * P, 5 * Q
        head = Q if 5 * P <= 7 * Q else 2 * Q
        lo = max(P, shift + head)
        hi = min(P + (P - 1) // 2, shift + head + (Q - 1) // 2)
        assert any(
            R <= n <= 85 * R and R <= n - shift <= 85 * R
            and small_digits(n, 3) and small_digits(n - shift, 5)
            for n in range(lo, hi + 1)
        )
        checked += 1
    return checked


if __name__ == "__main__":
    print(f"{check_differences()} exact difference intervals; {check_translates()} translated windows")
