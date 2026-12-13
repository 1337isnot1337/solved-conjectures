"""Check Fishburn's interwoven examples with outward-rounded integer bounds.

All intervals have implicit denominator SCALE. The final cross length is
identified with its matching chord by the exact equation in proof.md.
The rest of the length classes must have strictly disjoint enclosures.
"""

from itertools import combinations
from math import isqrt

SCALE = 1 << 220
ONE = (SCALE, SCALE)
TWO = (2 * SCALE, 2 * SCALE)


def require(ok, context):
    if not ok:
        raise ValueError(context)


def subtract(x, y):
    return x[0] - y[1], x[1] - y[0]


def multiply(x, y):
    products = [a * b for a in x for b in y]
    return min(products) // SCALE, -(-max(products) // SCALE)


def twice_cos_half(m):
    """Enclose 2 cos(pi/(2m)), the largest root of 2 T_m(x/2).

    For m >= 4 the gap to 2 of this root is < 4/m^2, while the gap
    for the second largest root is >= 9/m^2 by the chord bound on sine.
    Evaluate the polynomial sign at p/SCALE using homogeneous integers.
    """
    low = 2 * SCALE - (4 * SCALE) // (m * m)
    high = 2 * SCALE
    while high - low > 1:
        p = (low + high) // 2
        a, b = 2, p
        for _ in range(2, m + 1):
            a, b = b, p * b - SCALE * SCALE * a
        if b > 0:
            high = p
        else:
            low = p
    return low, high


def lengths(m):
    t = twice_cos_half(m)
    u = subtract(multiply(t, t), TWO)  # 2 cos(pi/m)
    if m % 2:
        rho = subtract(t, ONE)
    else:
        # Positive root of 3r^2 - u r - 1 = 0.
        lo, hi = u
        rho = ((lo + isqrt(lo * lo + 12 * SCALE**2)) // 6,
               (hi + isqrt(hi * hi + 12 * SCALE**2)) // 6 + 1)
    require(u[1] < 2 * rho[0] and rho[1] < SCALE, (m, "convexity"))

    cosines = [TWO, u]
    for _ in range(2, m + 1):
        cosines.append(subtract(multiply(u, cosines[-1]), cosines[-2]))

    # Index 0 = outer, 1 = inner, 2 = cross. Gap is in half-steps.
    boxes = {}
    rr = multiply(rho, rho)
    for gap in range(1, m + 1):
        if gap % 2:
            base = (SCALE + rr[0], SCALE + rr[1])
            boxes[2, gap] = subtract(base, multiply(rho, cosines[gap]))
        else:
            boxes[0, gap] = subtract(TWO, cosines[gap])
            boxes[1, gap] = multiply(rr, boxes[0, gap])

    # Odd m: (1+r)^2 = t^2. Even m: 1+r^2+ur = 4r^2.
    last = (2, m if m % 2 else m - 1)
    match = (0, m - 1) if m % 2 else (1, m)
    a, b = boxes.pop(last), boxes[match]
    require(max(a[0], b[0]) <= min(a[1], b[1]), (m, "matched length"))
    right = 0
    for left, upper in sorted(boxes.values()):
        require(left > right, (m, "separation"))
        right = upper
    return last, match


def main():
    tested = 0
    for m in range(4, 65):
        last, match = lengths(m)
        for omitted in (None, 0, 1):  # the two deletion orbits
            vertices = [i for i in range(2 * m) if i != omitted]
            classes = set()
            for i, j in combinations(vertices, 2):
                gap = min(j - i, 2 * m - j + i)
                key = (2 if gap % 2 else i % 2, gap)
                classes.add(match if key == last else key)
            require(len(classes) == 3 * m // 2 - 1, (m, omitted))
            tested += 1
    print(f"Verified {tested} interwoven examples (m = 4 through 64).")


if __name__ == "__main__":
    main()
