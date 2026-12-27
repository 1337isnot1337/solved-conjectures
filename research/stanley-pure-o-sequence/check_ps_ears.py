"""Cross-check Klee–Nugent example and the rectangle calculation, Python 3.10+."""

from collections import Counter
from itertools import combinations, permutations, product


def require(value, detail):
    if not value:
        raise ValueError(detail)


def powerset(seq):
    for k in range(len(seq) + 1):
        yield from combinations(seq, k)


def check_complex():
    # Each letter stands for a whole disjoint block. Lower case b means B_0.
    atoms = "AbYZFEG"
    w = {atom: 2 * 4**i for i, atom in enumerate(atoms)}

    def size(label):
        return sum(w[i] for i in label)

    n = size(atoms)
    rows = [
        ("", ("A", "bYE", "ZFG")),
        ("A", ("b", "ZF", "YEG")),
        ("Ab", ("Y", "Z", "EFG")),
    ]
    for simplex, parts in rows:
        require(sorted(simplex + "".join(parts)) == sorted(atoms), parts)

    # Membership only depends on the set of blocks contained in full.
    def member(face, i):
        return all(not set(p) <= face for p in rows[i][1])

    def union(face):
        return any(member(face, i) for i in range(len(rows)))

    for chosen in powerset(atoms):
        face = set(chosen)
        for i in (1, 2):
            if member(face, i):
                old = any(member(face, j) for j in range(i))
                boundary = not set(rows[i][0]) <= face
                require(old == boundary, (i, face))
    for circuit in ("ZFG", "AZF"):
        require(not union(set(circuit)), circuit)
        require(all(union(set(circuit) - {i}) for i in circuit), circuit)
    require(union(set("AFG")), "circuit elimination")

    # Form the reversed numerator directly from the three products.
    num = Counter()
    for _, parts in rows:
        for chosen in powerset(parts):
            num[size("".join(chosen))] += (-1) ** len(chosen)
    labels = [p for _, parts in rows for p in parts]
    require(len({size(p) for p in labels}) == 9, "distinct lengths")
    require(num[0] == 3 and num[n] == -1, num)
    require(all(num[size(p)] == -1 for p in labels), num)
    require(sum(max(k, 0) for k in num.values()) == 10, num)
    covers = {frozenset(s) for s in powerset(labels) if sum(map(size, s)) == n}
    expected = {frozenset([*parts, *simplex]) for simplex, parts in rows}
    require(covers == expected, covers)

    # Independently assign the nine lengths to all possible corner axes.
    # Each corner must use a different cover since each has a private label.
    # The small cover owns its three labels. Each successive corner has
    # precisely three unassigned labels. The rest are inherited by axes.
    def choices(previous, index):
        simplex, parts = rows[index]
        inherited = [0, 0, 0]
        parents = {}
        for label in simplex:
            p, axis = next((j, own.index(label))
                           for j, (_, own) in enumerate(previous) if label in own)
            if axis in parents:
                return
            parents[axis] = p
            inherited[axis] = previous[p][0][axis]
        for order in permutations(parts):
            corner = tuple(size(v) + h for v, h in zip(order, inherited))
            if sum(corner) != n:
                continue
            if all(all(corner[k] <= previous[p][0][k]
                       for k in range(3) if k != axis)
                   for axis, p in parents.items()):
                yield previous + [(corner, order)]

    options = [[]]
    counts = []
    for i in range(3):
        options = [out for prev in options for out in choices(prev, i)]
        counts.append(len(options))
    require(counts[0] == 6 and counts[1] and not counts[2], counts)
    print(f"{n} vertices, dimension {n-4}, 128 membership patterns, "
          f"512 label subsets, {len(covers)} covers, assignments {counts}")


def direct(corners):
    """Count every divisor once without using the rectangle decomposition."""
    cells = set()
    for p in corners:
        cells.update(product(*(range(i) for i in p)))
    degree = sum(corners[0]) - 3
    reversed_h = Counter(degree - sum(x) for x in cells)
    num = Counter()
    for j, coeff in reversed_h.items():
        for i, factor in enumerate((1, -3, 3, -1)):
            num[i + j] += coeff * factor
    return num


def sweep(corners):
    n = sum(corners[0])
    skyline = []
    parents = {}
    num = Counter({0: len(corners), n: -1})
    for p in corners:
        u, v, _ = p
        left = [q for q in skyline if q[1] > v]
        gone = [q for q in skyline if q[0] <= u and q[1] <= v]
        right = [q for q in skyline if q[0] > u]
        require(skyline == left + gone + right, (p, skyline))
        if left:
            parents[p, 0] = left[-1]
        if right:
            parents[p, 1] = right[0]
        for q in gone:
            parents[q, 2] = p
        for a, b in zip([left[-1][0] if left else 0] + [q[0] for q in gone],
                        [q[1] for q in gone] + [right[0][1] if right else 0]):
            num[u + v - a - b] += 1
        skyline = left + [p] + right
    for a, b in zip([0] + [q[0] for q in skyline], [q[1] for q in skyline] + [0]):
        num[n - a - b] += 1
    for p in corners:
        for j in range(3):
            q = parents.get((p, j))
            if q:
                require(q[j] < p[j] and all(q[k] >= p[k] for k in range(3)
                                            if k != j), (p, q, j))
            num[p[j] - (q[j] if q else 0)] -= 1
    return num


def check_sweep():
    total = 0
    for n in range(3, 10):
        points = [(x, y, n-x-y) for x in range(1, n-1) for y in range(1, n-x)]
        for m in range(1, 4):
            for group in combinations(points, m):
                expected = direct(group)
                for corners in permutations(group):
                    if all(p[2] >= q[2] for p, q in zip(corners, corners[1:])):
                        require(sweep(corners) == expected, corners)
                        total += 1
    print(f"All {total} ordered sweeps through degree 6 with 1–3 corners agree")


if __name__ == "__main__":
    check_complex()
    check_sweep()
