"""Short returns in disjoint 6- and 10-cycles. Run with plain Python 3."""

from itertools import product


def check(turns):
    """Choose actual arcs, adding one matching edge for each visited ring."""
    options = [(d, n - d) for n, d in turns]
    for arcs in product(*options):
        length = sum(arcs) + len(turns)
        for dyadic in (length, length - 2):
            if dyadic >= 4 and dyadic.bit_count() == 1:
                return
    raise AssertionError(turns)


def main():
    rings = (6, 10)
    closures = [(n, d) for n in rings for d in range(1, n // 2 + 1)]
    odd = [(n, d) for n, d in closures if d % 2]
    even = [(n, d) for n, d in closures if not d % 2]
    short_tips = [(6, 2), (10, 2)]
    a, b, c = (6, 1), (10, 3), (10, 1)
    cases = 0

    # A single return without a step-four controlled turn.
    for end in odd:
        check([end, c])
        cases += 1

    # Two returns landing at the same ring, including the consecutive-tip case.
    for end in even:
        for tip in [*short_tips, (10, 4)]:
            check([end, tip])
            cases += 1
        check([end, (10, 2), b])
        cases += 1

    # Distinct landing rings. At most one A or B. No consecutive C.
    for end, tip, turn in product(even, short_tips, odd):
        for ordinary in ([], [a], [b]):
            for count in range(len(ordinary) + 2):
                check([end, tip, turn] + ordinary + [c] * count)
                cases += 1

    print(f"All {cases} short return profiles hit a power of two or two more.")


if __name__ == "__main__":
    main()
