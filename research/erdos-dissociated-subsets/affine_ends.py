"""Exact numerical bounds in AFFINE-ENDS.md. Only standard-library arithmetic."""

from fractions import Fraction as Q


def psi(t):
    j = 1
    while 2 ** (j + 1) <= t:
        j += 1
    return j - 1 + t / 2**j


def bounds():
    marked = Q(14, 512)
    deep = Q(16, 512)
    for n in range(2, 513):
        weights = [Q(1, 2 ** (6 * i // n if n > 3 else 0)) for i in range(n)]
        t = 1 + Q(27, 4) * (n - 1)
        v = Q(432, 23) * sum(weights[:-1]) + 2 * weights[-1]
        marked += psi(t) / (n * (n - 1))
        deep += psi(v) / (n * (n - 1))
    assert marked < Q(3988, 1000) < 4
    assert deep < Q(4997, 1000) < 5
    return marked, deep


if __name__ == "__main__":
    marked, deep = bounds()
    print("Including tails, J < 3.988 and F - 2c < 4.997 on average in their respective cases.")
    print(f"Upper bounds rounded for display: {float(marked):.9f}, {float(deep):.9f}.")
