"""Check the ordinary real-distance construction in inner-contacts.md.

Integer arithmetic on a compressed grid. The change of slope of the overlap
at lag y-x is minus the product of the red and blue jumps at x and y.
"""

import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_end_depths import data, require

SAMPLES = (
    "10011100111110000010",
    "10000011111111011000110000",
    "1001111000111111010000000110",
    "1100010000010111010111101100",
    "100101011110011111010000000110",
)


def parameters(a):
    length = len(a)
    red, blue, m, pos, neg = data(a)
    K = set(pos) | {-j for j in neg}
    g = [1 + x - y for x, y in zip(a, reversed(a))]
    counts = {j: (red & (blue >> j)).bit_count() for j in range(length)}
    counts.update({-j: (blue & (red >> j)).bit_count() for j in range(length)})

    def c(k):
        return counts.get(k, 0)

    def tight(j):
        return g[j] == 2 and 2 * m - c(1 - j) - c(-1 - j) == 1

    require(length >= 8 and a[0] == 1 and a[-1] == 0 and sum(a) * 2 == length, "input")
    require(all(not g[j] for j in neg if 1 - j in K and -1 - j in K), "unit slope")
    require(
        not any(tight(j) and 1 - j in K and 2 - j in K for j in neg), "outer triple"
    )
    marked = [-j for j in neg if tight(j)]
    turns = [j for j in pos if j - 1 in K and j + 1 in K and g[j - 1] == 2 > g[j]]
    cover = 0
    for k in K:
        j = abs(k)
        start = (red & (blue >> j)) if k > 0 else (blue & (red >> j))
        cover |= start | (start << j)
    R = 0
    critical = []
    for k in sorted(K):
        r = 0
        while (
            k - r - 1 in K
            and k + r + 1 in K
            and (k < 0 or g[k - r - 1] == g[k + r] == 2)
        ):
            r += 1
        R = max(R, r)
        if k > 0 and r and k - r - 1 in K and k + r + 1 in K and g[k - r - 1] == 2:
            require(g[k + r] < 2, "radius")
            critical.append((k, r))
    return m, R, marked, turns, critical, cover.bit_count()


def coefficients(length, R):
    M = 64 * length
    tau = M**3
    H = 4 * tau * 2**40
    G = (8 * H + 1) * 2**40
    cut = 5 * G // 16
    # Use t=2^-80 and a common denominator for all heights.
    count = max(2, 1 + R)
    den = 2 ** (80 * (3 * count + 2) + 32)
    weights = Counter()

    def ordinary(d, z):
        if 0 < d < length * G:
            weights[d] += z

    def odd(s, width, z):
        # Sum the odd mask identity on distances 0 through s-1.
        for j in range(s):
            ordinary(j * G + width, z)
            ordinary((j + 1) * G - width, z)
            ordinary(j * G, -z)
            ordinary((j + 1) * G, -z)

    for s in range(1, count + 1):
        degree = 4 if s == 1 else 3 * s + 2
        power = den >> (80 * degree)
        scale = M if s == 2 else 1
        ordinary(s * G, scale * power)
        ordinary((length - s) * G, scale * power)
        if s == 1:
            odd(1, G // 2, -(power >> 26))
            odd(length - 1, G // 2, power >> 3)
            for j, mult in ((2, 1), (3, -2), (4, 1)):
                odd(1, j * G // 16, mult * (power >> 7))
            for lo, hi, level in (
                (cut, cut + 8 * H, -(power >> 3)),
                (cut + 8 * H, cut + 8 * H + 1, H * power),
            ):
                for j in range(1, length):
                    ordinary(j * G + lo, 2 * level)
                    ordinary(j * G + hi, -2 * level)
        else:
            odd(s, G // 2, power >> 20)
            if s == 2:
                ordinary((length - 1) * G, -3 * tau * power)
    # The uniform complement uses 1/(nG) at every positive grid distance.
    require(max(weights.values()) * (length // 2) * G < den, "ordinary coefficients")
    return G, den, {k: v for k, v in weights.items() if v}


def reconstruct(a, G, den, weights):
    # Compute the actual signed sum of distance columns by tracking jumps.
    L = len(a)
    width = L * G
    red = Counter()
    for i, bit in enumerate(a):
        if bit:
            red[i * G] += den
            red[(i + 1) * G] -= den
    for d, weight in weights.items():
        split, rem = divmod(d, G)
        for i in range(L - split):
            for j, left, right in (
                (i + split, i * G, (i + 1) * G - rem),
                (i + split + 1, (i + 1) * G - rem, (i + 1) * G),
            ):
                if j >= L or left == right or a[i] == a[j]:
                    continue
                jump = (a[j] - a[i]) * weight
                red[left] += jump
                red[right] -= jump
                red[left + d] -= jump
                red[right + d] += jump
    mass = height = last = 0
    for x, delta in sorted(red.items()):
        require(0 <= x <= width, "support")
        mass += height * (x - last)
        height += delta
        require(0 <= height <= den, "box")
        last = x
    require(height == 0 and 2 * mass == width * den, "balance")
    blue = Counter({0: den, width: -den})
    blue.subtract(red)
    return {x: v for x, v in red.items() if v}, {x: v for x, v in blue.items() if v}


def verify_masks(a, G, den, jumps, R):
    # Independently evaluate (2) on every phase of the compressed grid.
    L = len(a)
    M = 64 * L
    H = 4 * M**3 * 2**40
    cut = 5 * G // 16
    cuts = {0, G // 8, 3 * G // 16, G // 4, cut, cut + 8 * H, cut + 8 * H + 1, G // 2}
    cuts = sorted(cuts | {G - i for i in cuts})
    require(all(x % G in cuts for x in jumps), "unexpected cut")
    height = 0
    for i in range(L):

        def F(j, i=i):
            return a[i + j] - a[i] if 0 <= i + j < L else 0

        def V(j):
            return F(j) + F(-j)

        def D(j):
            return F(j) - F(-j)

        for x in cuts[:-1]:
            height += jumps.get(i * G + x, 0)
            S = -1 if 2 * x < G else 1
            d = x if S < 0 else G - 1 - x
            w = -S * (int(G // 8 <= d < 3 * G // 16) - int(3 * G // 16 <= d < G // 4))
            expected = den * a[i]
            for s in range(1, max(2, R + 1) + 1):
                power = den >> (80 * (4 if s == 1 else 3 * s + 2))
                expected += power * (M if s == 2 else 1) * (V(s) + V(L - s))
                if s == 1:
                    f = (
                        -(power >> 3)
                        if cut <= d < cut + 8 * H
                        else H * power
                        if d == cut + 8 * H
                        else 0
                    )
                    expected += f * (V(1) + S * D(1))
                    expected += S * ((power >> 3) * D(L - 1) - (power >> 26) * D(1))
                    expected += (power >> 7) * w * D(1)
                else:
                    expected += S * (power >> 20) * D(s)
                    if s == 2:
                        expected -= power * 3 * M**3 * V(L - 1)
            require(height == expected, "column expansion disagrees with masks")


def new_peak(red, blue, width):
    events = Counter()
    for x, r in red.items():
        for y, b in blue.items():
            events[y - x] -= r * b
    slope = height = peak = 0
    last = -width
    for lag, change in sorted(events.items()):
        height += slope * (lag - last)
        require(height >= 0, "negative overlap")
        peak = max(peak, height)
        last = lag
        slope += change
    require(slope == height == 0, "right tail")
    return peak


def verify(word, expected, equal=True):
    a = list(map(int, word))
    m, R, negative, positive, critical, covered = parameters(a)
    if equal:
        require(
            negative and positive and covered == len(a),
            "equal-only example with coverage",
        )
    G, den, weights = coefficients(len(a), R)
    red, blue = reconstruct(a, G, den, weights)
    verify_masks(a, G, den, red, R)
    peak = new_peak(red, blue, len(a) * G)
    gap = m * G * den**2 - peak
    require(gap > 0, "peak did not decrease")
    unit = G * den**2
    exponent = unit.bit_length() - gap.bit_length()
    if (gap << exponent) < unit:
        exponent += 1
    require(unit <= gap << exponent < 2 * unit, "gap interval")
    require(covered == len(a) and exponent == expected, "regression")
    print(len(a), m, negative, positive, critical, covered, exponent)
    return critical


if __name__ == "__main__":
    for word, p in zip(SAMPLES, (657, 629, 657, 627, 657), strict=True):
        verify(word, p)
    base = "111010000110"
    critical = verify("".join(bit * 5 for bit in base), 984, False)
    require((23, 2) in critical, "higher critical radius")
