"""Finite checks for the carry transfer. Run under standard Python, including -O."""

def valuation(m, q):
    v = 0
    while m % q == 0:
        m //= q
        v += 1
    return v


def check():
    tested = 0
    rejected = 0
    boxes = 0
    binom = [1]
    for i in range(1, 2011):
        binom.append(binom[-1] * (4 * i - 2) // i)
    for m in range(2, 2001):
        middle = binom[m]
        r = m
        q = 2
        while r > 1:
            if r % q == 0:
                v = valuation(r, q)
                r //= q**v
                c = valuation(middle, q)
                if v == 1:
                    # Compare the box with exact divisibility, including the
                    # possible leading carry one level beyond the box.
                    power = q * q
                    box = True
                    while power <= m:
                        if 2 * (m % power) >= power:
                            box = False
                        power *= q
                    if (c == 0) != (box and 2 * m < power):
                        raise ArithmeticError(("box", m, q))
                    boxes += 1
                for j in range(1, min(10, (q - 1) // 2) + 1):
                    left = valuation(binom[m - j], q)
                    right = valuation(binom[m + j], q)
                    if (left, right) != (c + v, c):
                        raise ArithmeticError(("translation", m, q, j))
                    rejected += c < v
                    tested += 1
            q += 1
    print(f"Checked {tested} two-sided translations ({rejected} failures of "
          f"governorship at the given prime) and {boxes} digit boxes.")


if __name__ == "__main__":
    check()
