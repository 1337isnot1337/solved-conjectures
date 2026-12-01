"""Exact power-gap certificate and digit-set checks for adjacent completions."""


def verify_power_gap():
    modulus = 9 * 43 * 49
    period = 42
    for base in (5, 7):
        assert pow(base, 2 + period, modulus) == pow(base, 2, modulus)
    differences = {
        (pow(5, i, modulus) - pow(7, j, modulus)) % modulus
        for i in range(2, 2 + period)
        for j in range(2, 2 + period)
    }
    return all(d % modulus not in differences for d in range(-22, 23, 2))


def allowed(n, p):
    while n:
        n, d = divmod(n, p)
        if d > p // 2:
            return False
    return True


def verify_difference(i, j):
    p5, p7 = 5**i, 7**j
    a = [n for n in range(p5 // 2) if allowed(n, 5) and allowed(n + 1, 5)]
    b = [n for n in range(p7 // 2) if allowed(n, 7) and allowed(n + 1, 7)]
    actual = {x - y for x in a for y in b}
    lo, hi = -max(b), max(a)
    expected = set(range(lo, hi + 1)) - {lo + 4, hi - 4}
    assert actual == expected, (i, j)


if __name__ == "__main__":
    assert verify_power_gap()
    checks = 0
    for i in range(2, 6):
        for j in range(2, 5):
            if 5 ** (i - 1) <= 7**j and 7 ** (j - 1) <= 5**i:
                verify_difference(i, j)
                checks += 1
    print(f"Verified the period-42 certificate and {checks} full difference sets.")
