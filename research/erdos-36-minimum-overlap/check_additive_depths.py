"""Author checks for additive-depths.md. All overlap comparisons use integers."""

import sys
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_cyclic_propagation import endpoint_counts, exchange, slope
from check_cyclic_timing import setup
from check_plateau_exchanges import correlate_heights, require


def path(a, info):
    length = len(a)
    _, contacts, _, g, radius, deficit, _, _ = info
    depth = max(radius.values())
    eta = 128 * length
    scale = 4 * eta * eta
    large = 32 * length
    p = next(i for i, z in enumerate(g) if z < 2)
    extra = {
        v + 1: length - v - p - 1
        for v in range(depth + 1)
        if v + p < length and not any(g[v : v + p + 1])
    }
    usable = {v for v in range(depth + 1) if g[v] or v + 1 in extra}
    exceptional = set()
    for k in contacts:
        v = radius[k]
        j = -k
        if k < 0 and v and not g[v] and g[j + v] == 2 and deficit(k, v + 1) == 1:
            require(
                any(i in usable and v - 1 - i in usable for i in range(v)),
                "missing sum",
            )
            if v + 1 not in extra:
                exceptional.add(k)
    raw = {}
    for s in range(1, depth + 2):
        weight = large if s - 1 in usable else 1
        q = scale // 8
        if s == 1:
            q = scale // 2 + 1
        elif g[s - 1] == 1:
            i = s - 1 if a[s - 1] else length - s
            if any(a[h] != a[i] for h in range(max(0, i - s), min(length, i + s + 1))):
                q = -scale // 2

        def add(j, val, s=s, weight=weight):
            raw.setdefault(s, {})
            raw[s][j] = raw[s].get(j, 0) + weight * val

        add(2 * s, scale)
        add(2 * (length - s), q)
        if s in extra:
            add(2 * extra[s], 3 * scale // (2 * (2 - g[p])))
        if s == 1 and g[1] == 0:
            for j in range(1, length - 1):
                add(2 * j, scale // eta)
                add(2 * j + 2, scale // eta)
                add(2 * j + 1, -2 * (scale // eta))
    return scale, raw, exceptional


def replay(a, info, t=0):
    result = path(a, info)
    scale, raw, exceptional = result
    m, contacts, _, _, radius, _, _, _ = info
    fine = [x for x in a for _ in range(2)]
    size = len(fine)
    vectors = {}
    for s, row in raw.items():
        vec = [0] * size
        for j, c in row.items():
            for i in range(size - j):
                value = c * (fine[i + j] - fine[i])
                vec[i] += value
                vec[i + j] -= value
        require(sum(vec) == 0, "mass")
        vectors[2 * s + 1] = vec
    for i, v in enumerate(fine):
        first = next((w[i] for w in vectors.values() if w[i]), 0)
        require(first * (1 - 2 * v) >= 0, ("inward", i))
    knots = {2 * k: (radius[k], k in exceptional) for k in contacts}
    for k in contacts:
        if k + 1 in radius:
            d = min(radius[k], radius[k + 1])
            knots[2 * k + 1] = (
                d,
                all(h in exceptional for h in (k, k + 1) if radius[h] == d),
            )
    for q, (r, quad) in knots.items():
        hi = 2 * r + 3 + int(quad)
        coeff = [0] * (hi + 1)
        for i in range(max(0, -q), min(size, size - q)):
            j = i + q
            for v, x in vectors.items():
                if v > hi:
                    break
                coeff[v] += scale * (x[i] * (1 - fine[j]) - fine[i] * x[j])
                for z, y in vectors.items():
                    if v + z > hi:
                        break
                    coeff[v + z] -= x[i] * y[j]
        require(
            not any(coeff[:-1]) and coeff[-1] < 0,
            ("".join(map(str, a)), q, r, quad, coeff, exceptional),
        )
    if t:
        h = 2 * len(raw) + 1
        den = scale * t**h
        coefficients = [den // len(a)] * size
        for s, row in raw.items():
            for j, c in row.items():
                coefficients[j] -= c * t ** (h - 2 * s - 1)
        require(den % len(a) == 0 and min(coefficients) >= 0, "ordinary coefficients")
        red = [x * den for x in fine]
        for j, c in enumerate(coefficients[1:], 1):
            for i in range(size - j):
                value = c * (fine[i + j] - fine[i])
                red[i] += value
                red[i + j] -= value
        require(
            min(red) >= 0 and max(red) <= den and 2 * sum(red) == size * den,
            "complement",
        )
        counts = correlate_heights(red, den)
        require(max(counts) < 2 * m * den**2, ("peak", t))
        return sorted(exceptional), [
            i - size + 1 for i, u in enumerate(counts) if u == max(counts)
        ]
    return sorted(exceptional)


def identities():
    # Test both end coefficients of the affine formula (4), then the
    # bilinear formula (6). No assumption on balance, contacts or end bits.
    cases = 0
    for a in product(range(2), repeat=8):
        length = len(a)
        b = [1 - u for u in a]

        def dot(p, z):
            return p[0] * z[0] + p[1] * z[1]

        def corr(x, y, k):
            return sum(x[h] * y[h + k] for h in range(len(x) - k))

        def slopes(x, a=a, b=b):
            return [corr(x, b, k) - corr(a, x, k) for k in range(len(x) + 1)]

        if a[0] == 1 and not a[-1]:
            e = length - 1
            odd = [-1] + [0] * (e - 1) + [-1]
            for j in range(1, length):
                require(
                    corr(odd, b, j) + corr(list(a), odd, j) == -b[j] - a[e - j],
                    "positive odd end term",
                )
                require(
                    corr(b, odd, j) + corr(odd, a, j) == -b[e - j] - a[j],
                    "negative odd end term",
                )
        p = list(zip(a, b[::-1], strict=True))
        z = list(zip(b, a[::-1], strict=True))
        c = [corr(a, b, k) for k in range(length + 1)]
        columns = []
        for s in range(1, length // 2 + 1):
            short = exchange(a, s)
            long = exchange(a, length - s)
            for cyclic in (0, 1):
                x = [u + cyclic * v for u, v in zip(short, long, strict=True)]
                end = [p[length - s + t] if cyclic else p[t] for t in range(s)]
                slopes_x = slopes(x)
                for q in range(s, length - s + 1):
                    value = 2 * (c[q - s] + c[q + s] - 2 * c[q]) + sum(
                        dot(end[t], z[q + t]) - dot(p[t], z[q - s + t])
                        for t in range(s)
                    )
                    require(value == slopes_x[q], "boundary slope")
                columns.append((s, x, end, slopes_x))
        for i, u, end, _ in columns:
            for s, v, _, row in columns:
                if i + s > length // 2:
                    continue
                change = list(zip([-x for x in v], v[::-1], strict=True))
                for j in range(i + s, length - i - s + 1):
                    value = (
                        2 * row[j]
                        - row[j - i]
                        - row[j + i]
                        + sum(
                            dot(p[t], change[j - i + t]) - dot(end[t], change[j + t])
                            for t in range(i)
                        )
                    )
                    require(value == corr(u, v, j) + corr(v, u, j), "boundary product")
                    cases += 1
    print("mixed products", cases)


def test_all():
    total = odd = 0
    for n in range(2, 11):
        for z in combinations(range(1, 2 * n - 1), n - 1):
            a = [1] + [int(i in z) for i in range(1, 2 * n - 1)] + [0]
            info = setup(a)
            if not info or not info[6]:
                continue
            out = replay(a, info)
            total += 1
            odd += bool(out)
    require((total, odd) == (178, 4), "small checks")
    print("below one through 20, including exceptional", total, odd)


def examples():
    records = [
        ("10011000000001011111111001110110010010", 9, [-12], [24]),
        ("11010000001110000010101111111100", 8, [-8], [16]),
        ("1000100000011011110000011110011111111000", 10, [-8], [16]),
        ("1100001110001000000000101111111111111100011000", 12, [-19, -18], [36]),
        ("10010000101000111110100011110110", 8, [-6], [12]),
    ]
    for w, m, critical, peak in records:
        a = list(map(int, w))
        info = setup(a)
        require(info and info[0] == m and info[6] and not info[7], "hypotheses")
        require(endpoint_counts(a, info[1]) == (len(a) // 2,) * 2, "coverage")
        out = replay(a, info, 2**40)
        require(out == (critical, peak), out)
        print(len(a), "exceptional, new peak at half indices", out)
    a = list(map(int, "1000000011101001111000101011110110"))
    info = setup(a)
    require(
        info[6] and replay(a, info, 2**40) == ([-6], [12]), "repaired radius-two sum"
    )
    require(
        max(info[4].values()) == 2 and slope(a, -6, exchange(a, 6)) == -17,
        "last direction",
    )
    m, _, _, g, radii, *_ = info
    heights = correlate_heights(a, 1)

    def count(k):
        return heights[len(a) - 1 + k] if abs(k) < len(a) else 0

    exceptions = {
        k: r
        for k, r in radii.items()
        if k < 0
        and r >= 1
        and not g[r]
        and g[-k + r] == 2
        and count(k - r - 1) == m - 1
        and count(k + r + 1) == m
    }
    require(exceptions == {-7: 1, -6: 2} and g[:3] == [2, 0, 0], "exceptional radii")
    red = [3 * v for v in a]
    for i in range(len(a) - 7):
        delta = a[i + 7] - a[i]
        red[i] += delta
        red[i + 7] -= delta
    require(
        min(red) >= 0 and max(red) <= 3 and sum(red) == 3 * sum(a), "alternate move"
    )
    require(9 * info[0] - max(correlate_heights(red, 3)) == 5, "drop of 5/9")
    a = list(map(int, "10000000111000111100010011111110"))
    info = setup(a)
    require(info[3][:4] == [2, 0, 0, 0] and info[4][-6] == 2, "long variant")
    require(2 * (len(a) - 4) in path(a, info)[1][3], "additional column")
    require(replay(a, info, 2**40) == ([], [12]), "strict linear variant")


if __name__ == "__main__":
    identities()
    test_all()
    examples()
