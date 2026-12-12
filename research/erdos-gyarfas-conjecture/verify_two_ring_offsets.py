"""Reproduce the finite tests in TWO-RING-OFFSETS.md. Standard Python only."""

from itertools import combinations, product


def four_links(r, forbidden, top, bottom):
    """Can two disjoint arcs on each ring form one forbidden circuit?"""
    i, j, k, ell = top
    x = j - i + ell - k
    order = sorted(range(4), key=bottom.__getitem__)
    a, b, c, d = sorted(bottom)
    y = b - a + d - c
    for length, pair in [(y, order[:2]), (r - y, order[1:3])]:
        if x + length + 4 in forbidden and (0 in pair) != (1 in pair):
            return True
        if r - x + length + 4 in forbidden and (1 in pair) != (2 in pair):
            return True
    return False


def check_rings(r):
    forbidden = {
        (1 << k) + offset
        for k in range(2, (2 * r).bit_length())
        for offset in [0, 2]
    }
    points = [0] * r
    counts = [0] * (r + 1)
    full = (1 << r) - 1

    def allowed(x, y, first):
        if min(x, r - x) == 1 and min(y, r - y) < first:
            return False
        if min(y, r - y) == 1 and min(x, r - x) < first:
            return False
        return all(a + b + 2 not in forbidden for a in (x, r - x) for b in (y, r - y))

    def extend(k):
        counts[k] += 1
        if k == r:
            raise AssertionError(points)
        choices = full
        for i in range(k):
            choices &= masks[k - i][points[i]]
        while choices:
            bit = choices & -choices
            choices -= bit
            z = bit.bit_length() - 1
            for a, b, c in combinations(range(k), 3):
                if four_links(r, forbidden, (a, b, c, k), (points[a], points[b], points[c], z)):
                    break
            else:
                points[k] = z
                extend(k + 1)

    for first in range(1, r // 2 + 1):
        if not allowed(1, first, first):
            continue
        # Rotate the nonzero allowed bottom differences by each possible image.
        masks = []
        for x in range(r):
            mask = sum(1 << y for y in range(1, r) if allowed(x, y, first))
            masks.append([((mask << z) & full) | (mask >> (r - z)) for z in range(r)])
        points[1] = first
        extend(2)
    return [c for c in counts if c]


def marked_words(n):
    """Binary singletons and crossed pairs with effect 0 or ±(d-1)."""
    if n == 0:
        yield ()
    if n > 0:
        for suffix in marked_words(n - 1):
            for letter in ("A", "B"):
                yield (letter,) + suffix
    if n > 1:
        for suffix in marked_words(n - 2):
            for effect in ("0", "1", "-1"):
                yield (effect,) + suffix


def planar_check(d, word):
    if len(set(word)) == 1 and word[0] in ("A", "B"):
        return False
    # Charges are in half-edges. Each crossed pair consists of B followed by A.
    charges = []
    for token in word:
        if token in ("A", "B"):
            charges.append((d * int(token == "B"), None))
        else:
            charges.extend([(d, int(token) * (d - 1)), (0, None)])
    for deleted in [()] + list(combinations(range(2 * d), 2)):
        value = 0
        sign = 1
        i = 0
        while i < len(charges):
            single, double = charges[i]
            if i in deleted:
                i += 1
            elif double is not None and i + 1 not in deleted:
                value += sign * double
                i += 2
            else:
                value += sign * single
                sign *= -1
                i += 1
        m = d - len(deleted) // 2
        if abs(value) in (m, m + 1):
            return True
    raise AssertionError(word)


def connected(x, y):
    """Superpose pairing 01,23,... on x and 12,34,... on y."""
    partner = {}
    for order, start in ((x, 0), (y, 1)):
        for i, a in enumerate(order):
            b = order[(i + (-1) ** (i + start)) % len(order)]
            partner.setdefault(a, []).append(b)
    stack = [x[0]]
    seen = set()
    while stack:
        a = stack.pop()
        if a not in seen:
            seen.add(a)
            stack.extend(partner[a])
    return len(seen) == len(x)


def common_crossings():
    count = 0
    for c, u in product(range(1, 22, 2), repeat=2):
        middle = list(range(2, c + 2))
        outside = list(range(c + 2, c + 2 + u))
        top = [0, 1] + middle + outside
        bottom = middle + [0, 1] + outside
        assert connected(bottom, top)
        # Alternate top starts with a plus, bottom with a minus.
        coeff = {a: (-1) ** i for i, a in enumerate(top)}
        for i, a in enumerate(bottom):
            coeff[a] -= (-1) ** i
        assert coeff == {a: 2 if a == 0 else -2 if a == 1 else 0 for a in top}
        count += 1
    return count


if __name__ == "__main__":
    print("Common crossings", common_crossings(), flush=True)
    for d in range(3, 7):
        count = sum(planar_check(d, word) for word in marked_words(2 * d))
        print("Marked words", 2 * d, count, flush=True)
    expected = {
        6: [1],
        10: [2],
        18: [5, 7, 3],
        34: [11, 61, 206, 152, 15, 1],
        66: [25, 438, 6487, 50560, 140923, 110601, 35327, 10706, 7, 1],
    }
    for size, profile in expected.items():
        result = check_rings(size)
        assert result == profile, (size, result)
        print("Ring", size, sum(result), result, flush=True)
