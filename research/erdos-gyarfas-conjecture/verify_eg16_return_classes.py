"""Finite tests for EG16-RETURN-CLASSES.md, standard Python 3.12."""

from fractions import Fraction
from itertools import combinations


def near_power(x, first, q):
    above = first
    while above < x:
        above *= q
    return min(abs(x - above), abs(x - above // q)) if above > first else above - x


def check_orders():
    cases = 0
    for d in range(1, 257):
        v = (d & -d).bit_length() - 1
        odd = d >> v
        q = 2
        while (q - 1) % odd:
            q *= 2
        possible = {pow(2, k, d) for k in range(v, v + q.bit_length() - 1)}
        # Independently follow multiplication by two until a repeat.
        orbit = []
        x = 1 % d
        while x not in orbit:
            orbit.append(x)
            x = (2 * x) % d
        assert set(orbit[orbit.index(x):]) == possible
        assert (2 % d in possible) == (d % 4 != 0)
        for z in possible:
            assert (z * q) % d == z
        cases += len(possible)
    print(cases, "recurrent residues for d through 256")


def check_digits():
    for q in (2, 4, 8, 16):
        rows = q + 1
        valid = [x for x in range(1 << rows)
                 if not (x & ((x >> 1) | ((x & 1) << q)))]
        assert max(x.bit_count() for x in valid) == q // 2
        assert sum(1 << k for k in range(0, q, 2)) in valid

        lam = Fraction(2 * rows, q)
        constant = 1024 * q**2
        scale = 4
        while scale < 32 * q * constant:
            scale *= q
        start = scale
        n = 1
        for h in range(1, 21):
            base = 1
            while base < constant * lam**h / h:
                base *= q
            available = base * h // (h + 1) + 1
            blocks, last = divmod(available, rows)
            digits = blocks * (q // 2) + min(q // 2, (last + 1) // 2)
            assert base >= 8 * rows * (h + 1)
            assert abs(digits - base * h / ((h + 1) * lam)) <= rows
            n *= digits
            assert n <= scale // (32 * h)
            scale *= base
            assert n <= scale / (start * lam**h)

        # Downscaled toy versions for exhaustive two-place comparisons.
        base = q
        while base < 8 * q:
            base *= q
        digits = [d for d in range(base * 2 // 3 + 1)
                  if d % rows in range(0, q, 2)]
        points = [start * (base * b + a) for b in digits for a in digits]
        for i, j in combinations(range(len(points)), 2):
            assert near_power(points[j] - points[i], 4, q) > j - i
        print("ratio", q, "rows", rows, "test pairs", len(points) * (len(points) - 1) // 2)


def check_recentering():
    cases = 0
    for step in range(1, 33):
        if step % 4 == 0:
            continue
        for i in range(4):
            for gap in range(12, 129):
                baseline = 2 + gap * step
                center = gap * step + (i + gap) * step // 2 - i * step // 2
                lengths = range(baseline, baseline + (gap + 1) * step, step)
                for target in range(center - gap // 4, center + gap // 4 + 1):
                    if (target - 2) % step == 0:
                        assert target in lengths
                        cases += 1
    print(cases, "recentered residue tests")


if __name__ == "__main__":
    check_orders()
    check_digits()
    check_recentering()
