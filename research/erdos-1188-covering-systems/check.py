"""Exhaust a two-group instance of the construction, using only exact arithmetic."""

from itertools import product
from math import gcd, prod

W = 2**3 * 3**3
SELECTORS = (5, 7, 11)
ROUGH = (13, 17, 19)
Q = prod(SELECTORS + ROUGH)
ALL = (1 << Q) - 1
DIVISORS = [d for d in range(1, W + 1) if W % d == 0]
LABELS = list(product(range(2), range(4), range(4)))


def crt(*pairs):
    """Return the modulus and least residue for coprime (modulus, residue) pairs."""
    m, a = 1, 0
    for n, b in pairs:
        a += m * (((b - a) * pow(m, -1, n)) % n)
        m *= n
    return m, a


def mask_on_multiples_of_w(modulus, residue):
    """Bit u denotes z = u (mod Q), z = 0 (mod W)."""
    d = gcd(W, modulus)
    assert residue % d == 0
    n = modulus // d
    assert Q % n == 0 and gcd(n, W) == 1
    return (ALL // ((1 << n) - 1)) << (residue % n)


def symbol(p, group, first, second):
    # The shared prime sees the low bit, each group's largest prime the high bit.
    j = int(p != 13)
    flag = int(p == (17, 19)[group])
    return flag * 4 + ((first >> j) & 1) * 2 + ((second >> j) & 1)


def forced_classes():
    return [crt((p**a, d * p ** (a - 1)), (d, 0))
            for p in (2, 3) for a in range(1, 4) for d in range(1, p)]


def auxiliary_classes():
    allowed = dict(zip(SELECTORS, (2, 4, 4)))
    allowed.update({13: 4, 17: 8, 19: 8})
    for p, bound in allowed.items():
        for d, r in zip(DIVISORS, range(bound, p), strict=False):
            yield crt((p, r), (d, 0))
        assert p - bound <= len(DIVISORS)
    for p in ROUGH:
        for i, q in enumerate(SELECTORS):
            # Project the full table onto p and one selector.
            pairs = {(symbol(p, *label), label[i]) for label in LABELS}
            bad = sorted(set(product(range(allowed[p]), range(allowed[q]))) - pairs)
            assert len(bad) <= len(DIVISORS)
            for d, (a, b) in zip(DIVISORS, bad, strict=False):
                yield crt((p, a), (q, b), (d, 0))


def label_class(label, s):
    largest = (17, 19)[label[0]]
    return crt((s, 0), (13, symbol(13, *label)),
               (largest, symbol(largest, *label)))


def verify():
    if not __debug__:
        raise RuntimeError("run without -O")
    # A partial group uses the first differing base-four digit as selector.
    for m in range(17):
        first, second = divmod(m, 4)
        for a, b in product(range(4), repeat=2):
            ways = int(a < first) + int(a == first and b < second)
            assert ways == int(4 * a + b < m)

    forced = forced_classes()
    witnesses = {}
    for v in range(W):
        hits = [c for c in forced if v % c[0] == c[1]]
        assert bool(hits) == (v != 0)
        if len(hits) == 1:
            witnesses[hits[0]] = v
    assert set(witnesses) == set(forced)

    auxiliary = list(auxiliary_classes())
    masks = [mask_on_multiples_of_w(*c) for c in auxiliary]
    free = ALL
    for hit in masks:
        free &= ~hit
    assert free.bit_count() == len(LABELS)
    points = {}
    for label in LABELS:
        pairs = list(zip(SELECTORS, label))
        pairs.extend((p, symbol(p, *label)) for p in ROUGH)
        _, u = crt(*pairs)
        points[label] = u
        # This checks every possible assignment of a word to one modulus.
        for s in DIVISORS:
            assert free & mask_on_multiples_of_w(*label_class(label, s)) == 1 << u
    assert len(set(points.values())) == len(LABELS)

    # Pick a different permutation in each group, then minimize on W-multiples.
    main = {}
    for g in range(2):
        for j, s in enumerate(DIVISORS):
            w = (5 * j + 3 * g) % 16
            label = g, w // 4, w % 4
            main[label] = label_class(label, s)
    assert set(main) == set(LABELS)
    classes = forced + auxiliary + list(main.values())
    assert len({m for m, _ in classes}) == len(classes)
    assert all(1 < m and W * Q % m == 0 and 0 <= r < m for m, r in classes)

    suffix = [0]
    for hit in reversed(masks):
        suffix.append(suffix[-1] | hit)
    covered = 0
    for c in main.values():
        covered |= mask_on_multiples_of_w(*c)
    assert covered | suffix[-1] == ALL
    keep = []
    for i, hit in enumerate(masks):
        missing = ALL ^ (covered | suffix[-2 - i])
        if missing:
            assert missing & hit == missing
            u = (missing & -missing).bit_length() - 1
            keep.append((auxiliary[i], u))
            covered |= hit
    assert covered == ALL

    # Check private integers against the actual congruences in the final cover.
    final = forced + [c for c, _ in keep] + list(main.values())
    private = [(c, crt((W, 0), (Q, points[t]))[1]) for t, c in main.items()]
    private.extend((c, crt((W, 0), (Q, u))[1]) for c, u in keep)
    # On the rough coordinates choose a word whose only match requires W | z.
    u = next(points[t] for t, (m, _) in main.items() if m % W == 0)
    private.extend((c, crt((W, v), (Q, u))[1]) for c, v in witnesses.items())
    assert len(private) == len(final)
    for c, z in private:
        assert [a for a in final if z % a[0] == a[1]] == [c]
    print(f"period {W * Q}, {Q} multiples of W, {len(points)} labels")
    print(f"{len(points)*len(DIVISORS)} checked assignments, "
          f"{len(classes)} classes reduced to {len(final)}, "
          f"{len(private)} private integers")


if __name__ == "__main__":
    verify()
