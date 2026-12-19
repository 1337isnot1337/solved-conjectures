"""Check the five-cover large star using the four-cover LP machinery."""
from fractions import Fraction
from math import comb, isqrt

from four_star import GRAM, System, require


def dot(a, b, d):
    # Thousandths of the squared norm spent on label coordinates.
    u = [0, 1000, 600, 615, 840, 1000]
    lower = d*isqrt(GRAM**2*u[a]*u[b] // (10**6*a*b))
    denom = comb(a, 2)*comb(b, 2)*(5-a)*(5-b)
    if denom:
        common = comb(d, 2)*(5-a-b+d) + d*(a-d)*(b-d)
        lower += common*isqrt(GRAM**2*(1000-u[a])*(1000-u[b]) // (10**6*denom))
    return lower


def cases():
    for a in range(1, 6):
        i = (1 << a) - 1
        yield i, 0, 0
        for b in range(a, 6):
            for d in range(max(1, a+b-5), a+1):
                if a == b == d:
                    continue
                j = (1 << d) - 1 + (((1 << (b-d)) - 1) << a)
                require(i <= j <= 31 and (i & j).bit_count() == d)
                yield i, j, dot(a, b, d)


def main():
    total = 0
    for i, j, g in cases():
        s = System(i, j, g, False, full=31, floor=650, target=Fraction(5, 28))
        total += s.check_box((500, 10000, 4500, 5000, 95918, 17698, 815595, 0))
    print(f"Five-arm star: {total} integer bounds checked")


if __name__ == "__main__":
    main()
