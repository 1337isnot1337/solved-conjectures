"""Check the finite lifting arguments for the diameter-three work."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path
from sys import argv


def verify(ok, reason):
    if not ok:
        raise ValueError(reason)


def check_paley(q):
    # Use a prime congruent to 3 modulo 4.
    verify(q % 4 == 3 and all(q % i for i in range(2, q)), "field")
    c = {x * x % q for x in range(1, q)}
    cross = {(0, 0)} | {(x, 0) for x in c} | {(0, x) for x in c}
    sets = [cross] + [{(x, s * x % q) for x in range(q)} for s in c]
    counts = Counter()
    for block in sets:
        verify(len(block) == q, "block size")
        d = {((x - u) % q, (y - v) % q) for (x, y), (u, v)
             in product(block, repeat=2)}
        d.remove((0, 0))
        counts.update(d)
    verify(len(counts) == q * q - 1 and max(counts.values()) == 1, "coverage")
    for r, s in combinations(sets, 2):
        terms = {((x - u) % q, (y - v) % q) for (x, y), (u, v) in product(r, s)}
        verify(len(terms) == q * q, "mixed translates")
    print("square-slope input", q, "colors", len(sets), "differences", len(counts))


def product_sizes():
    # Enumerate the binary extension degrees, retaining the null dimension.
    valid = set()

    def visit(degrees, remaining):
        if not degrees or len(degrees) * (2 ** remaining) >= 14:
            valid.add(tuple(degrees))
        for k in range(degrees[-1] if degrees else 1, remaining + 1):
            visit(degrees + [k], remaining - k)

    visit([], 5)
    verify(valid == {(), (1,), (1, 1)}, "source count")
    verify(max(14 + p + q + p * q for p in range(3) for q in range(3)) + 8 < 32,
           "two field blocks")
    print("product degrees", sorted(valid))


def column_partitions(candidates):
    """Choose one permutation per repeated symbol rather than per uncovered cell."""
    families = sorted(candidates, key=len)

    def branch(masks, rows):
        if not masks:
            yield rows
            return
        rest = masks[1:]
        for p in masks[0]:
            children = [[r for r in group if r & p == 0] for group in rest]
            if all(children):
                children.sort(key=len)
                yield from branch(children, rows + (p,))

    yield from branch(families, ())


def align(a, b):
    """Is the disjointness relation between two columns a perfect matching?"""
    if any(max((p & r).bit_count() for r in b) > 2 for p in a):
        return False
    return all(sum(not p & r for r in b) == 1 for p in a) and all(
        sum(not p & r for p in a) == 1 for r in b)


def check_grids(path):
    data = path.read_bytes()
    verify(sha256(data).hexdigest() ==
           "a7b19955e81ff9abeba0ba74fcc63bd13bd7ff0f77164038a595b8097faea979",
           "catalogue digest")
    squares = data.decode("ascii").splitlines()
    verify(len(squares) == len(set(squares)) == 564, "square count")
    indices = range(7)
    cells = [tuple(7 * i + p[i] for i in indices) for p in permutations(indices)]
    masks = [sum(1 << j for j in entry) for entry in cells]
    survivor = []
    joint = []
    for record, square in enumerate(squares, 1):
        s = [int(i) for i in square]
        verify(len(s) == 49 and all(sorted(t) == list(indices) for i in indices
               for t in (s[7*i:7*i+7], s[i::7])), "Latin square")
        opt = [[[] for _ in indices] for _ in indices]
        for positions, mask in zip(cells, masks):
            symbols = [s[i] for i in positions]
            if len(set(symbols)) == 6:
                missing = next(i for i in indices if i not in symbols)
                repeated = sum(symbols) - 21 + missing
                opt[missing][repeated].append(mask)
        parts = []
        for i in indices:
            cols = [c for c in column_partitions([opt[i][j] for j in indices if i != j])]
            if not cols:
                break
            parts.append(cols)
        if len(parts) == 7:
            survivor.append(record)
            # Every two completed columns have to line up, even before
            # asking for a common choice of row order for all seven.
            if all(any(align(x, y) for x, y in product(c, d))
                   for c, d in combinations(parts, 2)):
                joint.append(record)
    print("squares permitting individual completions", survivor)
    print("squares permitting every pair of columns", joint)
    verify(len(survivor) == 15 and not joint, "grid case unresolved")


if __name__ == "__main__":
    product_sizes()
    for prime in (3, 7, 11, 19, 23, 31, 43):
        check_paley(prime)
    if len(argv) == 2:
        check_grids(Path(argv[1]))
    else:
        print("Pass the McKay order-seven isotopy file to check the grid search.")
