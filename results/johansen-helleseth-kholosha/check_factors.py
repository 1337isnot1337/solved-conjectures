#!/usr/bin/env python3
"""Exact checks of the twisted traces, the path correction and small primitive factors."""

from functools import lru_cache
from math import gcd, prod

from check import field
from check_companion import walsh


MODULI = (0, 3, 7, 11, 19, 37, 67, 131, 285, 529, 1033, 2053, 4179, 8219,
          16427, 32771, 65581)


def data(n):
    powers, mul = field(n, MODULI[n])
    mask = 0
    for i in range(n):
        a = 1 << i
        t = 0
        for _ in range(n):
            t = a ^ mul(t, t)
        assert t in (0, 1)
        mask |= t << i
    signs = [1 - 2 * ((x & mask).bit_count() % 2) for x in range(1 << n)]
    return powers, mul, signs


@lru_cache(None)
def gold(n, step):
    powers, _, signs = data(n)
    order = (1 << n) - 1
    return sum(signs[powers[(i * ((1 << step) + 1)) % order] ^ powers[order - i]]
               for i in range(order))


def correction(r, q, runs):
    """Sum over labelled start sets modulo r with gaps 1 or 3 and some 3."""
    total = 0
    for bits in range(1, (1 << r) - 1):
        starts = [i for i in range(r) if bits >> i & 1]
        gaps = [b - a for a, b in zip(starts, starts[1:] + [starts[0] + r])]
        if set(gaps) - {1, 3}:
            continue
        cuts = [i for i, gap in enumerate(gaps) if gap == 3]
        total += q ** len(cuts) * prod(
            runs[b - a - 1] for a, b in zip(cuts, cuts[1:] + [cuts[0] + len(gaps)]))
    return total


def check(d):
    q = 1 << d
    powers, mul, signs = data(d)
    # Use the trace pairing rather than the coordinate dot product.
    dual = [sum((signs[mul(x, 1 << i)] < 0) << i for i in range(d)) for x in range(q)]
    assert sorted(dual) == list(range(q))
    elements = powers[:q - 1]
    diagonal = [0] * q
    for i, x in enumerate(elements):
        diagonal[x] = signs[powers[q - 1 - i]]

    def apply(column):
        assert column[0] == 0
        walsh(column)
        return [diagonal[x] * column[dual[x]] for x in range(q)]

    references = {2: [1, 2], 3: [1, -4, 8], 4: [1, 0, 0, 64],
                  5: [1, 4, 0, 0, 0, 4096, 32768]}
    count = min(7, 16 // d)
    limit = max(count, len(references.get(d, [])) - 1)
    traces = [[0] * d for _ in range(limit + 1)]
    for i, x in enumerate(elements):
        column = [0] * q
        column[x] = 1
        for r in range(1, limit + 1):
            column = apply(column)
            for a in range(d):
                # Sum (W^r)[y, y^(2^a)] over y by fixing the column x.
                traces[r][a] += column[powers[(i << (d - a)) % (q - 1)]]

    runs = [1]
    column = diagonal.copy()
    for _ in range(count):
        runs.append(sum(column))
        column = apply(column)
    for r in range(1, count + 1):
        extra = correction(r, q, runs)
        for a in range(d):
            target = (-1) ** (r - 1) * gold(d * r, gcd(d, a))
            assert traces[r][a] + extra == target, (d, r, a)

    if d in references:
        # For prime powers the sum of the primitive character over the
        # nonidentity powers only contributes at the index d/p.
        p = 2 if d == 4 else d
        coeffs, moments = [1], [0]
        for r in range(1, len(references[d])):
            row = traces[r]
            assert all(row[a] == row[gcd(d, a) % d] for a in range(d))
            moment, rem = divmod(row[d // p] - row[0], d)
            assert rem == 0
            moments.append(moment * (-1) ** r)
            value = sum(moments[j] * coeffs[r - j] for j in range(1, r + 1))
            term, rem = divmod(value, r)
            assert rem == 0
            coeffs.append(term)
        assert coeffs == references[d], (d, coeffs)
    print(f"d={d}: {count * d} twisted traces checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for index in range(2, 9):
        check(index)
