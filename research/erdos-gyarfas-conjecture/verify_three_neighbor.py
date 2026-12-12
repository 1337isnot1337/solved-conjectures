"""Star contractions and short returns in disjoint 6- and 10-cycles. Run with plain Python 3."""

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


def check_stars():
    """Test possible two-block neighborhoods using just the mandatory edges."""
    cases = 0
    for external in range(3):
        # Keep 3-external leaves so the center still has degree three.
        leaves = list(range(1, 4 - external))
        b = leaves + ([0] if external >= 1 else [])
        c = leaves + ([0] if external == 2 else [])
        for first, second in product([None, *b], [None, *c]):
            graph = {}

            def edge(x, y):
                graph.setdefault(x, set()).add(y)
                graph.setdefault(y, set()).add(x)

            for u in leaves:
                edge(0, u)
            for name, contacts, center in [('B', b, first), ('C', c, second)]:
                for u in contacts:
                    edge(u, (name, u))
                    if u != center:
                        edge((name, u), (name, center))

            def forbidden(path):
                if len(path) in (4, 8) and path[0] in graph[path[-1]]:
                    return True
                return len(path) < 8 and any(
                    forbidden([*path, w]) for w in graph[path[-1]] if w not in path
                )

            if not any(forbidden([v]) for v in graph):
                raise AssertionError((external, first, second))
            cases += 1
    print(f"All {cases} star neighborhoods force a square or octagon.")


def main():
    check_stars()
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
