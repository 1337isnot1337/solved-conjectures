"""Check both sides of the path and cycle parity identity by direct enumeration."""

from itertools import combinations


def simple_objects(n, edges):
    """List unoriented simple cycles and nonempty paths as edge masks."""
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, 1 << i))
        adj[v].append((u, 1 << i))
    cycles = []
    paths = []

    def visit(vertices, mask):
        start, end = vertices[0], vertices[-1]
        if start < end:
            paths.append((mask, (1 << start) | (1 << end)))
        for w, bit in adj[end]:
            if w not in vertices:
                visit(vertices + [w], mask | bit)
            elif (w == start and len(vertices) >= 3 and start == min(vertices)
                  and vertices[1] < end and len(vertices).bit_count() == 1):
                cycles.append(mask | bit)

    for v in range(n):
        visit([v], 0)
    return cycles, paths


def forest(n, edges, used, ends):
    """Check acyclicity and the parity condition, including isolated vertices."""
    components = [1 << i for i in range(n)]
    for i, (u, v) in enumerate(edges):
        if (used >> i) & 1:
            continue
        a, b = components[u], components[v]
        if a == b:
            return False
        for j in range(n):
            if components[j] in (a, b):
                components[j] = a | b
    return all((c & ends).bit_count() % 2 == 0 for c in set(components))


def count(n, edges):
    cycles, paths = simple_objects(n, edges)

    def pack_cycles(start, used):
        total = 1  # stop here, including the empty family
        for j in range(start, len(cycles)):
            if not (cycles[j] & used):
                total += pack_cycles(j + 1, used | cycles[j])
        return total

    def pack_paths(menu, start, used, ends):
        total = int(forest(n, edges, used, ends))
        for j in range(start, len(menu)):
            mask, tips = menu[j]
            if not (mask & used or tips & ends):
                total += pack_paths(menu, j + 1, used | mask, ends | tips)
        return total

    values = [pack_cycles(0, 0)]
    for allowed in (lambda m: (m + 1).bit_count() == 1,
                    lambda m: (m + 2).bit_count() == 1):
        menu = [(a, b) for a, b in paths if allowed(a.bit_count())]
        values.append(pack_paths(menu, 0, 0, 0))
    if len({v % 2 for v in values}) != 1:
        raise AssertionError((n, edges, values))
    return values


def main():
    checked = 0
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        for k in range(len(pairs) + 1):
            for edges in combinations(pairs, k):
                count(n, edges)
                checked += 1
    print(f"All {checked} labelled simple graphs of orders 1 through 5 passed.")
    examples = [
        (6, list(combinations(range(6), 2))),
        (7, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (4, 5), (5, 6), (6, 0)]),
        (8, [(i, (i + 1) % 8) for i in range(8)]),
        (10, [(0, 4), (0, 6), (0, 7), (1, 5), (1, 7), (1, 8), (2, 5), (2, 8),
              (2, 9), (3, 6), (3, 8), (3, 9), (4, 7), (4, 9), (5, 6)]),
    ]
    for n, edges in examples:
        print(n, len(edges), *count(n, edges))


if __name__ == "__main__":
    main()
