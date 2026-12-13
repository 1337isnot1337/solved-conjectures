"""Star contractions, hexagon repairs and short returns. Run with plain Python 3."""

from itertools import combinations, product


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


def pairings(ports):
    if not ports:
        yield ()
    for i in range(1, len(ports)):
        for rest in pairings(ports[1:i] + ports[i + 1:]):
            yield ((ports[0], ports[i]), *rest)


def one_cycle(first, second):
    # On four or six points, a split into circuits requires a common pair.
    return len(first) == 1 or not set(first).intersection(second)


def check_hexagon():
    """Classify every abstract obstruction to the zero- or two-step lift."""
    vertices = tuple(range(6))
    cases = failures = 0
    repairs = [(None, None), *product(vertices[::2], vertices[1::2])]
    for even, odd in repairs:
        if even is None:
            position = [i % 2 for i in vertices]  # Isolated hubs.
        else:
            position = [3 * (i % 2) for i in vertices]
            position[odd], position[even] = 1, 2
        obstacles = []
        for count in (2, 4, 6):
            for ports in combinations(vertices, count):
                choices = list(pairings(ports))
                arcs = []
                for shift in (0, 1):
                    order = ports[shift:] + ports[:shift]
                    pairs = list(zip(order[::2], order[1::2]))
                    cost = sum((j - i) % 6 for i, j in pairs)
                    arcs.append(({tuple(sorted(p)) for p in pairs}, cost))
                for inside in choices:
                    paths = []
                    for i, j in inside:
                        a, b = sorted((position[i], position[j]))
                        paths.extend(range(a, b + 1))
                    length = len(paths) - len(inside)
                    if even is None and length:
                        continue
                    if len(set(paths)) != len(paths):
                        continue
                    for outside in choices:
                        if not one_cycle(inside, outside):
                            continue
                        cases += 1
                        if not any(cost - length in (0, 2) and one_cycle(old, outside)
                                   for old, cost in arcs):
                            obstacles.append((outside, count + length))

        def side(pair):
            return (pair[1] - pair[0]) % 6 in (1, 5)

        expected = []
        for ports in combinations(vertices, 4):
            if even is None or (even not in ports and odd not in ports):
                expected.extend((m, 4) for m in pairings(ports) if all(map(side, m)))
        if even is not None:
            for m in pairings(vertices):
                if (min(even, odd), max(even, odd)) in m:
                    continue
                if sum(map(side, m)) == 2 and any(j - i == 3 for i, j in m):
                    expected.append((m, 7))
        if sorted(obstacles) != sorted(expected):
            raise AssertionError((even, odd, obstacles, expected))
        failures += len(obstacles)
    print(f"Hexagon: {cases} linkages, exactly {failures} listed obstructions.")


def main():
    check_stars()
    check_hexagon()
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
