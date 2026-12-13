"""Exact checks for the two-scale labels in PAIRED-SCALES.md and ONE-COLORING.md.

No sign search is needed for the probabilistic theorem. All residues below
are integer numerators with denominator P for vectors and P**2 for norms.
"""
from collections import Counter
from itertools import combinations
from random import Random


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def pair(s, D):
    j = s % D if s >= D else 0
    return j, s - j


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def path(B, D, H, A, a, d, counts, selected):
    Q, U = B ** (D * D // 4), B ** 12
    P = A * Q ** D
    check(10 <= D <= B and A % H == 0, 'dimensions')
    check(H == 1 or A >= H * B ** (4 * D * D), 'rounding budget')
    check(A <= d and 2 * B * d < P, 'step')
    endpoints = list(range(D)) + list(range(D, D * D + 1, D))
    powers = [B ** s for s in range(D * D + 1)]
    digits = [Q ** r for r in reversed(range(D))]
    den = P * P

    # Independent routes: directly round n, or expand the three start,
    # increment and carry variables x_l, v_l, z_l from Section 2.
    def coord(t, j):
        factor = powers[j] * t
        return [(factor * h) % P for h in digits]

    coeff = {E: [coord(H * t, E) for t in (a // H, d // H, 1)]
             for E in endpoints}
    quadratic = {}
    for j in range(D):
        x, v, z = coeff[j]
        quadratic[j] = (dot(x, x), 2 * dot(x, v), 2 * dot(x, z),
                        dot(v, v), 2 * dot(v, z), dot(z, z))

    boxes, labels, rows = [], [], []
    for i in range(B):
        n = a + i * d
        f = (a % H + i * (d % H)) // H
        counts['nonzero floor terms'] += int(f != 0)
        lift = {E: [x + i * v + f * z for x, v, z in zip(*coeff[E])]
                for E in endpoints}
        mon = (1, i, f, i * i, i * f, f * f)
        box, second, rows_i = [], {}, {}
        for j in range(D):
            row = coord(n - n % H, j)
            check(row == [v % P for v in lift[j]], 'carry identity')
            box.extend(U * b // P for b in row)
            rows_i[j] = row
            wraps = [v // P for v in lift[j]]
            norm = dot(row, row)
            for E in endpoints:
                if E < j:
                    continue
                scale = powers[E - j]
                direct = scale * norm % den
                # First reduce all six coefficients, then use the
                # correction stored at E. This tests (4), including signs.
                poly = sum(t * (scale * q % den)
                           for t, q in zip(mon, quadratic[j]))
                correction = 2 * P * dot(wraps, lift[E])
                check((poly - correction) % den == direct, 'phase identity')
                counts['negative reduced expressions'] += int(poly < correction)
                counts['phase identities'] += 1
                second[j, E] = U * direct // den
        labels.append((tuple(box), tuple(second.values())))
        boxes.append(tuple(box))
        rows.append((rows_i, second, n % H))
    check(max(Counter(labels).values()) <= 2, 'triple collision')
    counts['paths'] += 1
    counts['rounded paths'] += int(H != 1)
    counts['negative starts'] += int(a < 0)

    for i, j, k in combinations(range(B), 3):
        if not boxes[i] == boxes[j] == boxes[k]:
            continue
        counts['common-box triples'] += 1

        def corrected(t, l):
            ys, _, r = rows[t]
            return [x + powers[l] * r * q for x, q in zip(ys[l], digits)]

        def diff(t, l):
            return [x - y for x, y in zip(corrected(t, l), corrected(i, l))]

        w = diff(j, 0)
        check([(j - i) * x for x in diff(k, 0)] ==
              [(k - i) * x for x in w], 'unrounded affine lift')
        check(max(map(abs, w)) * 2 * Q >= P, 'lower bound')
        # Squared slope is num / denom.
        num, denom = dot(w, w), (j - i) ** 2 * den
        s = next(s for s, t in enumerate(powers) if t * num * B ** 6 >= denom)
        check(powers[s] * num * B ** 5 < denom, 'curvature interval')
        l, E = pair(s, D)
        selected.add((D, l, E))
        for t in (j, k):
            check(diff(t, l) == [powers[l] * x for x in diff(t, 0)],
                  'scaled affine lift')
        total = 0
        for t, c in ((i, k - j), (j, i - k), (k, j - i)):
            u, y = corrected(t, l), rows[t][0][l]
            scale = powers[E - l]
            check(scale * abs(dot(u, u) - dot(y, y)) * U < den,
                  'norm rounding error')
            total += c * scale * dot(u, u)
        check(total * (j - i) ** 2 ==
              (j - i) * (k - j) * (k - i) * powers[s] * num, 'Vandermonde')
        check(4 * B * den < total * U and 2 * total < den, 'separation')
        check(len({rows[t][1][l, E] for t in (i, j, k)}) >= 2, 'selected cell')


def main():
    counts, selected = Counter(), set()
    for D in range(10, 81):
        endpoints = set(range(D)) | set(range(D, D * D + 1, D))
        for s in range(D * D + 1):
            j, E = pair(s, D)
            check(0 <= j < D and E in endpoints and j <= E and E + j == s,
                  'scale decomposition')
            counts['scale decompositions'] += 1
    rng = Random(176)
    for B, D in ((10, 10), (13, 11)):
        Q = B ** (D * D // 4)
        for H in (1, 8):
            A = 1 if H == 1 else H * B ** (4 * D * D)
            P = A * Q ** D
            for r in (0, 1, 2, 3, 4, D - 1):
                d = A * (Q ** r) + (H - 1)
                path(B, D, H, A, 1 - P + H // 2, d, counts, selected)
            for r in (1, 2, 3):
                d = A * B ** r + H - 1
                path(B, D, H, A, P + H, d, counts, selected)
            for a, d in ((-1, A), (-P, P // (2 * B) - 1),
                         (P // 2 - 7, P // (4 * B) + 1),
                         (rng.randrange(-2 * P, 2 * P), rng.randrange(A, P // (2 * B)))):
                path(B, D, H, A, a, d, counts, selected)
    check(counts['common-box triples'] and counts['nonzero floor terms'] and
          counts['negative reduced expressions'] and any(j > 0 for _, j, _ in selected),
          'sample coverage')
    counts['distinct selected triples (D,j,E)'] = len(selected)
    for item, n in sorted(counts.items()):
        print(f'{item} = {n}')


if __name__ == '__main__':
    main()
