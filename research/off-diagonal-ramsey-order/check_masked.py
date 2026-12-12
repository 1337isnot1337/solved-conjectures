"""Finite checks for the masked pencil proof. Run with python3 -B.

We enumerate one-batch hit schedules conditional on an unsampled center.
A Poisson count of mean log 2 has probability 1/2 of being zero. This
makes all expectations here exact. The examples test identities only.
"""

from fractions import Fraction
from itertools import combinations
from random import Random

from check_projection import points, dot


def check_constants():
    """Power margins before o(1) terms in the near-balanced argument."""
    eps = Fraction(1, 10**7)
    u, c, w = Fraction(1, 10000), Fraction(1, 100), Fraction(1, 1000)
    p, batches = 10**6, 10**12
    assert p % 2 == batches % 2 == 0
    assert u * batches > 13 * p
    assert 2 * c - Fraction(4, 100) < -3 * eps
    assert 2 * u + w + 3 * eps < Fraction(2, 1000)
    assert w - 3 * eps - 4 * u > Fraction(4, 10000)
    assert Fraction(2, 1000) - c < -Fraction(7, 1000)
    assert c * batches / 2 > 25
    assert (u - 6 * eps) * p / 2 > 25
    assert 4 * u + 6 * eps < Fraction(1, 1000)
    assert Fraction(7, 10) + Fraction(4, 100) < 1 - 3 * eps - u
    assert Fraction(1, 2) - 3 * eps - 4 * u > Fraction(4, 10000)
    assert (1 - 3 * eps - c) * 2 > Fraction(16, 10)


def schedules(d, q, cells):
    rng = Random(100 * d + 10 * q + int(cells))
    pts = list(points(d, q))
    planes = [frozenset(i for i, z in enumerate(pts) if not dot(z, v, q))
              for v in pts]
    if cells:
        assert d == 3
        first, second = planes[:2]
        a = frozenset(rng.sample(sorted(first), q))
        b = frozenset(rng.sample(sorted(second - first), 2 * q))
        support = a | b
    else:
        support = frozenset(rng.sample(range(len(pts)), (d + 1) * q))
    assert len(support) % q == 0
    pairs = nonzero = tests = profiles = 0
    for z in range(len(pts)):
        pencil = [h for h in planes if z in h]
        own = set()
        if cells:
            own = a if z in first else b if z in second else set()
        outside = sorted(support - own - {z})
        bits = {v: 1 << i for i, v in enumerate(outside)}
        masks = [sum(bits.get(v, 0) for v in h) for h in pencil]
        # b_z = 1/scale. Each entry below is (scale - 1) times X_{H,r}.
        scale = 2 ** ((len(support) - len(own)) // q)
        assert scale > 1
        rows = [[scale * int(not (t & mask)) - 1 for mask in masks]
                for t in range(2 ** len(outside))]
        profiles += len(rows)
        for i, mask in enumerate(masks):
            assert Fraction(sum(row[i] for row in rows), len(rows)) == (
                Fraction(scale, 2 ** mask.bit_count()) - 1
            )
        for i, j in combinations(range(len(masks)), 2):
            shared = masks[i] & masks[j]
            assert len(pencil[i] & pencil[j]) == (1 if d == 2 else q + 1)
            if d == 2:
                assert not shared
            pairs += 1
            nonzero += bool(shared)
            # Formula (9) and conditional independence, including cases
            # with a nonempty own cell and a missing center.
            for hit in (False, True):
                group = [row for t, row in enumerate(rows) if bool(t & shared) == hit]
                if not group:
                    assert hit and not shared
                    continue
                means = [Fraction(0 if hit else scale, 2 ** (m & ~shared).bit_count()) - 1
                         for m in (masks[i], masks[j])]
                assert Fraction(sum(row[i] * row[j] for row in group), len(group)) == (
                    means[0] * means[1]
                )
                for k, index in enumerate((i, j)):
                    assert Fraction(sum(row[index] for row in group), len(group)) == means[k]
                tests += 1
        # Inclusion-exclusion with two selected batches. Each factor
        # can additionally be zeroed by fixed own-cell schedules.
        if z < 2 and len(rows) <= 512:
            chosen = rng.sample(range(len(pencil)), min(4, len(pencil)))
            for final in (False, True):
                gates = [set(rng.sample(sorted(own), len(own) // 2))
                         if final else set() for _ in range(2)]
                selected = [h for h in chosen if not pencil[h] & (gates[0] | gates[1])]
                moment = sum(sum(r[h] * s[h] for h in selected) ** 2
                             for r in rows for s in rows)
                formula = sum((1 - Fraction(scale, 2 ** masks[i].bit_count())
                               - Fraction(scale, 2 ** masks[j].bit_count())
                               + Fraction(scale**2, 2 ** (masks[i] | masks[j]).bit_count())) ** 2
                              for i in selected for j in selected)
                assert Fraction(moment, len(rows)**2) == formula
    return len(pts), profiles, pairs, nonzero, tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this check")
    check_constants()
    cases = [schedules(d, q, cells) for d in (2, 3) for q in (2, 3)
             for cells in ((False, True) if d == 3 else (False,))]
    print("centers, schedules, pairs, shared outside, conditional cases")
    print(tuple(map(sum, zip(*cases))))
    print("Power margins and masked moments passed.")
