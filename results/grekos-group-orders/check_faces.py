"""Small checks for the face estimates and the boundary construction."""

from fractions import Fraction
from itertools import product


def check_ideals():
    # Each point of the 3 by 3 box has all of its divisors in the box.
    grid = list(product(range(3), repeat=2))
    ideals = []
    for mask in range(3, 512, 2):
        points = [x for i, x in enumerate(grid) if mask & (1 << i)]
        if all((x, y) in points for a, b in points
               for x in range(a + 1) for y in range(b + 1)):
            ideals.append(mask)
    complement = {
        mask: max(Fraction((j & ~mask).bit_count(), j.bit_count() - 1)
                  for j in ideals)
        for mask in range(1, 512, 2)
    }
    for a, x in complement.items():
        for b, y in complement.items():
            total = 0
            for i, (s, t) in enumerate(grid):
                if a & (1 << i):
                    for j, (u, v) in enumerate(grid):
                        if b & (1 << j) and s + u < 3 and t + v < 3:
                            total |= 1 << (3 * (s + u) + t + v)
            assert complement[total] <= x * y
    print("nontrivial ideals, ordered set pairs", len(ideals), len(complement) ** 2)


def check_scales(h, s, m, digits):
    # Project N^2 along an axis. Full fibers count as free terms.
    c = max(2, s * (m - 1) + 1)
    length = s * (c - 1)
    ratio = s + m * length
    p = ratio
    end = p * ratio - 1
    free = {0}
    marks = []
    for scale in (1, p):
        free.update(range(scale, c * scale + 1))
        marks.append({scale * length * j for j in digits} - free)
    assert marks[0].isdisjoint(marks[1] | free)
    assert marks[1]
    avail = free | marks[0] | marks[1]
    # Integer bit i records reachability of height i.
    full = (1 << (end + 1)) - 1
    reached = sum(1 << x for x in free)
    for _ in range(h - 1):
        prev = reached
        for a in avail:
            reached |= prev << a
        reached &= full
    assert reached == full
    assert max(avail - marks[1]) * (s * m - 1) < end
    print("order, reserve, range, nonempty deleted marks, last height",
          h, s, m, len(marks[1]), end)


def check_carry():
    # 1 modulo 7 is attained via 8 by the two non-unit denominations.
    b, u, q = 7, 3, 4
    reps = {sum(t) % b: t for t in product((0, 2, 3), repeat=u)}
    assert len(reps) == b and sum(reps[1]) == 8
    for x in range(b ** q):
        rest = x
        paid = []
        for level in range(q):
            if rest < u * b:
                paid.extend([b ** level] * rest)
                rest = 0
                break
            terms = reps[rest % b]
            paid.extend(d * b ** level for d in terms if d)
            rest = (rest - sum(terms)) // b
            assert rest >= 0
        assert rest == 0 and sum(paid) == x and len(paid) <= q * u + u * b
    print("ordinary targets from modular lists", b ** q)


if __name__ == "__main__":
    check_ideals()
    check_scales(2, 1, 5, [1, 2, 3, 4])
    check_scales(5, 3, 3, [1])
    check_scales(4, 2, 4, [1, 2])
    check_carry()
