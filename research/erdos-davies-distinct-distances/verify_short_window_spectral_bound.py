"""Exact supporting checks for the short-window Fourier argument."""
from fractions import Fraction


def main():
    checks = 0
    for k in range(1, 101):
        # Integer numerators; each a_j has denominator k².
        a = {j: k - abs(j) for j in range(1 - k, k)}
        b = {
            j: sum(v * a.get(j - i, 0) for i, v in a.items())
            for j in range(2 - 2 * k, 2 * k - 1)
        }
        assert sum(a.values()) == k**2
        assert sum(b.values()) == k**4
        assert Fraction(b[0], k**4) == Fraction(2 * k**2 + 1, 3 * k**3)
        for j in range(-k // 4, k // 4 + 1):
            if 4 * abs(j) <= k:
                assert Fraction(b[j], k**4) >= Fraction(1, 16 * k)
                checks += 1
        # Averaging the polynomial over m equally spaced angles retains
        # just multiples of m. Check the exact alias-free example.
        m = 2 * k
        assert [j for j, v in b.items() if j % m == 0 and v] == [0]
    print(f"Passed {checks} low-band coefficient checks and 100 aliasing checks.")


if __name__ == "__main__":
    main()
