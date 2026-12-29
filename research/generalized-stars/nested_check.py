"""Short exhaustive regressions for the shifted intersection lemma."""
from itertools import combinations_with_replacement


def witness(rows, h, d):
    full = (1 << h) - 1
    n = len(rows)
    common = [full]
    for chosen in range(1, 1 << n):
        bit = chosen & -chosen
        meet = common[chosen - bit] & rows[bit.bit_length() - 1]
        common.append(meet)
        if chosen.bit_count() == d + meet.bit_count():
            for i, row in enumerate(rows):
                if not chosen >> i & 1 and row & meet == meet:
                    return chosen, i
    return None


def check(h, d, n):
    full = (1 << h) - 1
    total = 0
    for rows in combinations_with_replacement(range(1 << h), n):
        total += 1
        solution = witness(rows, h, d)
        if d == 1:
            assert solution is not None
            continue
        if n == h + d and all(z == full for z in rows):
            assert solution is None
            continue
        assert solution is not None
        chosen, spare = solution
        # Realize the nested members directly from the complemented rows.
        pieces = [(full ^ x) | 1 << (h + i) for i, x in enumerate(rows)]
        union = 0
        for i, piece in enumerate(pieces):
            if chosen >> i & 1:
                union |= piece
        assert union.bit_count() == h + d
        assert (union | pieces[spare]).bit_count() == h + d + 1
    return total


def main():
    first = sum(check(h, 1, max(1, 2 * h) + 1) for h in range(4))
    general = sum(check(h, d, h + d + extra)
                  for h in range(5) for d in range(2, 7 - h)
                  for extra in (0, 1))
    # Two copies of each singleton attain the shift-one threshold.
    for h in range(1, 9):
        rows = [1 << i for i in range(h) for _ in range(2)]
        assert witness(rows, h, 1) is None
    print(f"Shift one: {first} multisets, eight tight examples.")
    print(f"Higher shifts: {general} multisets.")


if __name__ == "__main__":
    main()
