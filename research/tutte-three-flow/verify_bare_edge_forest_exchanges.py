"""Check ear-forest exchange connectivity after identifying equal physical cuts."""

from itertools import combinations, combinations_with_replacement


def components(n, edges):
    shore = [{v} for v in range(n)]
    for u, v in edges:
        left = next(c for c in shore if u in c)
        right = next(c for c in shore if v in c)
        if left is not right:
            left.update(right)
            shore.remove(right)
    return shore


def replay(n, pairs):
    c = len(pairs)
    forests = {}
    for bits in range(1 << c):
        chosen = [p[(bits >> j) & 1] for j, p in enumerate(pairs)]
        parts = components(n, chosen)
        if len(parts) == 2:
            rooted = next(s for s in parts if 0 in s)
            forests[bits] = sum(1 << v for v in rooted)
    if not forests:
        return 0, 0
    cuts = set(forests.values())
    adjacent = {a: set() for a in cuts}
    for bits, old in forests.items():
        for j in range(c):
            new = forests.get(bits ^ (1 << j))
            if new is not None:
                adjacent[old].add(new)
    queue = [next(iter(cuts))]
    reached = set(queue)
    for a in queue:
        for b in adjacent[a] - reached:
            reached.add(b)
            queue.append(b)
    assert reached == cuts

    for mask in range(1, 1 << c):
        edges = [edge for j, pair in enumerate(pairs) if mask >> j & 1 for edge in pair]
        if n - len(components(n, edges)) <= mask.bit_count():
            break
    else:
        for u, v in combinations(range(n), 2):
            assert any((cut >> u ^ cut >> v) & 1 for cut in cuts)
        return len(forests), 1
    return len(forests), 0


def main():
    systems = forests = strict = 0
    for n in range(3, 6):
        choices = [((u,v),(u,w)) for u in range(n)
                   for v,w in combinations([z for z in range(n) if z != u], 2)]
        for pairs in combinations_with_replacement(choices, n-2):
            total, separates = replay(n, pairs)
            systems += 1
            forests += total
            strict += separates
    assert forests and strict
    print(f'{systems} paired-arc systems, {forests} independent selections: the cut exchange graphs are connected.')
    print(f'All {strict} systems with the strict rank inequalities separated every prescribed pair.')


if __name__ == '__main__':
    main()
