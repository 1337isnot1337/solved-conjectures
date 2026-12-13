"""Check the three-input row condition on a finite library of four-point weights."""

from itertools import combinations, combinations_with_replacement, permutations


POINTS = (1, 2, 4, 8)
PAIRS = tuple(x | y for x, y in combinations(POINTS, 2))


def table(*terms):
    # Each summand is a convex function of the intersection size.
    F = tuple(sum(c * max(0, (s & mask).bit_count() - offset)
                  for c, mask, offset in terms) for s in range(16))
    assert F[15] == 9
    return F


def examples():
    anchors, others = [], []
    for u in range(3, 9):
        for v in range(min(u, 9-u) + 1):
            anchors.append(table((u, 1, 0), (v, 2, 0), (9-u-v, 12, 1)))
            anchors.append(table((u, 1, 0), (v, 2, 0), (9-u-v, 15, 3)))
    for weight in range(1, 9):
        others.append(table((weight, 3, 1), (9-weight, 12, 1)))
        for more in range(1, 9-weight):
            rest = 9-weight-more
            others.append(table((weight, 3, 1), (more, 5, 1), (rest, 12, 1)))
            others.append(table((weight, 3, 1), (more, 14, 2), (rest, 13, 2)))
            anchors.append(table((weight, 1, 0), (more, 3, 1), (rest, 12, 1)))
    for a in range(1, 5):
        others.append(table((a, 7, 1), (9-2*a, 14, 2)))
    others.extend([table((3, 15, 1)), table((3, 3, 1), (3, 5, 1), (3, 9, 1))])
    others.extend([table((4, 15, 2), (1, 7, 2)), table((2, 7, 2), (2, 14, 2), (2, 11, 2), (3, 13, 2)),
                   table((3, 7, 2), (3, 11, 2), (3, 13, 2))])

    def admissible(family):
        return sorted({F for F in family if max(F[15]-F[15-x] for x in POINTS) <= 8})

    return admissible(F for F in anchors if max(F[x] for x in POINTS) >= 3), admissible(others)


def choices(F, u):
    x = max(F[s] for s in PAIRS)
    for y, p, q, r in permutations(POINTS):
        if F[15-y] <= min(6, 9-x) and F[y | p] + u < 11:
            yield y, p, q, r


def check_order(inputs, orders):
    for S in range(1, 8):
        masks = [sum(row[k+1] for k in range(3) if S >> k & 1) for row in orders]
        for i in range(3):
            weight = sum(F[m | (row[0] if i == j else 0)]
                         for j, (F, m, row) in enumerate(zip(inputs, masks, orders)))
            if weight >= 8*(S.bit_count()+1)-5:
                return False
    return True


def main():
    tested = special = 0
    anchors, others = examples()
    for A in anchors:
        y = min(POINTS, key=A.__getitem__)
        a = max(POINTS, key=A.__getitem__)
        order = (y, a, *(p for p in POINTS if p not in (y, a)))
        u, v = A[a], max(A[s] for s in PAIRS)
        for B, C in combinations_with_replacement(others, 2):
            x, z = (max(F[s] for s in PAIRS) for F in (B, C))
            if v+x+z > 8+u or u+min(x, z) > 8 or (v > 8 and u+max(x, z) > 8):
                continue
            if u == 8 and any(all(F[s] == 3 for s in PAIRS) for F in (B, C)):
                special += 1
                continue
            assert any(check_order((A, B, C), (order, b, c))
                       for b in choices(B, u) for c in choices(C, u)), (A, B, C)
            tested += 1
    print("Ordinary instances", tested, "exceptional instances", special)


if __name__ == "__main__":
    main()
