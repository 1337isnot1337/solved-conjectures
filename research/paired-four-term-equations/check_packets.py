"""Check the continuum of packet inequalities in PACKETS.md using integers."""
from collections import defaultdict
from fractions import Fraction
from itertools import pairwise
from pathlib import Path


def verify(left, right, height, atoms, verbose=True):
    # left and right in thousandths, height in hundredths.
    if not (3000 <= left < right and 0 < height <= 100):
        raise ValueError("parameter range")
    lo, hi = Fraction(left, 1000), Fraction(right, 1000)
    changes = defaultdict(lambda: [0] * 7)
    signals = defaultdict(lambda: defaultdict(lambda: [0] * 4))

    def hinge(record, j, p, q, w):
        # Changes in the two coefficients of w (p + q r)_+.
        a, b = 1000 * p + q * left, 1000 * p + q * right
        if a > 0 or (a == 0 and b > 0):
            record[lo][j] += w * p
            record[lo][j + 1] += w * q
        if a * b < 0:
            v = record[Fraction(-p, q)]
            w = w if q > 0 else -w
            v[j] += w * p
            v[j + 1] += w * q

    def signal(d, j, a, b, w):
        # (1+r-|a+br|)_+ - (r-1-|a+br|)_+
        # is 2 L_r((a+br)/2). The two center hinges cancel.
        rec = signals[d]
        hinge(rec, j, a + 1, b + 1, w)
        hinge(rec, j, a - 1, b - 1, w)
        hinge(rec, j, a - 1, b + 1, -w)
        hinge(rec, j, a + 1, b - 1, -w)

    data = []
    for a, b, w in atoms:
        if not w:
            continue
        x, y = 1000 * a + left * b, 1000 * a + right * b
        # The extrema of a+br and a/r+b occur at the endpoints.
        # For the signals include both endpoints, rounded outwards.
        low, high = sorted((x, y))
        margin = 1000 + right
        for d in range((low - margin) // 2000, (high + margin) // 2000 + 1):
            signal(d, 0, a - 2 * d, b, w)
        low_d, high_d = sorted((x // (2 * left), y // (2 * right)))
        for d in range(low_d - 1, high_d + 2):
            signal(d, 2, a, b - 2 * d, w)
        data.append((low, high, a, b, w))

    data.sort()
    for i, (_, high, a, b, w) in enumerate(data):
        for k in range(i, len(data)):
            low, _, c, d, z = data[k]
            if low > high + 2 * right:
                break
            p, q = a - c, b - d
            v = w * z if i == k else 2 * w * z
            # (h-|t|)_+ = (t+h)_+ - 2 t_+ + (t-h)_+.
            for j, x, y in ((0, 2, 0), (2, 0, 2)):
                hinge(changes, j, p + x, q + y, v)
                hinge(changes, j, p, q, -2 * v)
                hinge(changes, j, p - x, q - y, v)

    for rec in signals.values():
        a = b = c = d = 0
        for x in sorted(rec):
            i, j, k, l = rec[x]
            v = changes[x]
            v[4] += a * k + c * i + i * k
            v[5] += a * l + b * k + c * j + d * i + i * l + j * k
            v[6] += b * l + d * j + j * l
            a, b, c, d = a + i, b + j, c + k, d + l

    # P is 10000 times the cubic margin. Use homogeneous coordinates
    # throughout to test the four Bernstein coefficients by their signs.
    def coefficients(u, v):
        p, q = u.numerator, u.denominator
        s, t = v.numerator, v.denominator
        a, b, c, d = poly
        yield a * q**3 + b * p * q**2 + c * p**2 * q + d * p**3
        yield (3 * a * q**2 * t + b * (s * q**2 + 2 * p * q * t)
               + c * (p**2 * t + 2 * p * s * q) + 3 * d * p**2 * s)

    state = [0] * 7
    h = height
    cut = [lo] + sorted(x for x in changes if x != lo and any(changes[x])) + [hi]
    least = None
    for u, v in pairwise(cut):
        state = [a + b for a, b in zip(state, changes[u])]
        poly = [0] * 4
        for i in range(2):
            # Subtract (r+4) times the quadratic energy.
            c = 2 * (h * h - 10000) * state[i]
            b = 10000 * state[i] + (h * h + (100 - h)**2) * state[2 + i]
            poly[i] -= 4 * c
            poly[i + 1] -= c + 4 * b
            poly[i + 2] -= b
        for i in range(3):
            poly[i] += 16 * h * (h - 100) * state[4 + i]
            poly[i + 1] += 800 * h * state[4 + i]
        vals = [*coefficients(u, v), *coefficients(v, u)]
        if min(vals) <= 0:
            raise ArithmeticError((u, v, vals))
        least = min(vals) if least is None else min(least, *vals)
    if verbose:
        print(f"[{lo}, {hi}]: {len(data)} atoms, {len(cut)-1} pieces, "
              f"least cleared coefficient {least}", flush=True)
    return len(cut) - 1


if __name__ == "__main__":
    blocks = Path(__file__).with_name("packets.txt").read_text().strip().split("\n\n")
    start = 3925
    for block in blocks:
        header, *rows = block.splitlines()
        left, right, height = map(int, header.split())
        if left != start:
            raise ValueError("gap")
        atoms = []
        for row in rows:
            a, b, w = map(int, row.split())
            atoms.append((a, b, w))
            if a or b:
                atoms.append((-a, -b, w))
        verify(left, right, height, atoms)
        start = right
    if start != 4040:
        raise ValueError("wrong endpoint")
