"""Verify the rank-three socket-tree reduction and its two-tetrahedron host."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product

from verify_four_wire_replacements import host


COLUMNS = tuple(product((-1, 1), repeat=3))
ACTIONS = [
    tuple(COLUMNS.index(tuple(sign[j] * col[perm[j]] for j in range(3)))
          for col in COLUMNS)
    for perm in permutations(range(3)) for sign in COLUMNS
]
COEFFICIENTS = [row for row in product(range(3), repeat=3)
                if next((a for a in row if a), 0) == 1]


def mask_where(values):
    return sum(1 << i for i, flag in enumerate(values) if flag)


def balanced_on(row, bank):
    return (2 * (row & bank).bit_count() - bank.bit_count()) % 3 == 0


def mixed_banks(k):
    inputs = (1 << k) - 1
    outputs = inputs << k
    full = inputs | outputs
    return [bank for bank in range(1, full)
            if 3 <= bank.bit_count() <= 2*k-3
            and all(s & inputs and s & outputs for s in (bank, full ^ bank))]


def tree_size_test(k):
    banks = mixed_banks(k)
    all_banks = (1 << len(banks)) - 1

    @lru_cache(None)
    def zeros(row):
        return mask_where(balanced_on(row, bank) for bank in banks)

    @lru_cache(None)
    def disjoint_partners(index):
        bank = banks[index]
        return mask_where(not bank & other and (bank | other).bit_count() <= 2*k-2
                          for other in banks)

    @lru_cache(None)
    def tree_edges(rows):
        common = all_banks
        for row in rows:
            common &= zeros(row)
        if common:
            return 1
        # Put the last row on the second leaf to remove leaf-exchange symmetry.
        for split in range(1, 1 << (len(rows)-1)):
            left = right = all_banks
            for i, row in enumerate(rows):
                if split >> i & 1:
                    left &= zeros(row)
                else:
                    right &= zeros(row)
            if left.bit_count() > right.bit_count():
                left, right = right, left
            while left:
                bit = left & -left
                if disjoint_partners(bit.bit_length()-1) & right:
                    return 2
                left ^= bit
        return 0

    return tree_edges


def rank_three_profiles(k):
    inputs = (1 << k) - 1
    full = (1 << (2*k)) - 1
    counts = Counter()
    profiles = [tuple(word.count(i) for i in range(8))
                for word in combinations_with_replacement(range(8), k)]
    by_total = defaultdict(list)
    for h in profiles:
        total = tuple(sum(n * col[j] for n, col in zip(h, COLUMNS)) % 3
                      for j in range(3))
        by_total[total].append(h)
    tree_edges = tree_size_test(k)

    def transform(h, action):
        return tuple(h[i] for i in action)

    for total, left_profiles in by_total.items():
        for left in left_profiles:
            if any(transform(left, p) < left for p in ACTIONS):
                continue
            stabilizer = [p for p in ACTIONS if transform(left, p) == left]
            opposite = tuple(-a % 3 for a in total)
            for right in by_total[opposite]:
                if any(transform(right, p) < right for p in stabilizer):
                    continue
                cols = [col for side in (left, right) for n, col in zip(side, COLUMNS)
                        for _ in range(n)]
                basis = [mask_where(col[j] == 1 for col in cols) for j in range(3)]
                basis = {min(row, full ^ row) for row in basis}
                if len(basis) < 3 or inputs in basis:
                    continue
                rows = set()
                for coef in COEFFICIENTS:
                    values = [sum(a*b for a, b in zip(coef, col)) % 3 for col in cols]
                    if 0 in values:
                        continue
                    raw = mask_where(x == 1 for x in values)
                    row = min(raw, full ^ raw)
                    if row != inputs:
                        rows.add(row)
                assert basis <= rows and len(rows) <= 4
                counts[tree_edges(tuple(sorted(rows)))] += 1
    return dict(counts)


def arbitrary_width_zero_sums():
    checked = 0
    for rank in (2, 3):
        k = 2*rank + 2
        types = tuple(product((-1, 1), repeat=rank))
        for cols in combinations_with_replacement(types, k):
            # Find a nonempty zero list leaving two spare sockets, directly.
            assert any(all(sum(z) % 3 == 0 for z in zip(*sub))
                       for length in range(2, k-1) for sub in combinations(cols, length))
            checked += 1
    assert checked == 6519
    return checked


def four_wire_obstructions():
    full = 255
    banks = mixed_banks(4)
    single = [(s,) for s in banks if s < (s ^ full)]
    paths = [(s, t) for s, t in combinations(banks, 2)
             if not s & t and (s | t).bit_count() == 6]
    assert (len(single), len(paths)) == (82, 216)
    rows = [r for r in range(full) if r < (full ^ r) and r != 15 and balanced_on(r, full)]
    assert len(rows) == 42
    covers = [mask_where(any(balanced_on(r, s) for s in tree) for tree in single + paths)
              for r in rows]
    first = (1 << len(single)) - 1
    needs_two = 0
    for a, b, c in combinations(covers, 3):
        assert a & b & c
        needs_two += not (a & b & c & first)
    quartets = sum(not (a & b & c & d) for a, b, c, d in combinations(covers, 4))
    assert (needs_two, quartets) == (2536, 7512)
    return needs_two, quartets


def ternary_rank(rows, n):
    matrix = [[1 if r >> i & 1 else 2 for i in range(n)] for r in rows]
    rank = 0
    for i in range(n):
        pivot = next((j for j in range(rank, len(matrix)) if matrix[j][i]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        leading = matrix[rank][i]
        unit = [x * leading % 3 for x in matrix[rank]]
        for j in range(rank+1, len(matrix)):
            scale = matrix[j][i]
            if scale:
                matrix[j] = [(x - scale*y) % 3 for x, y in zip(matrix[j], unit)]
        rank += 1
    return rank


LOCAL = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 0), (3, 1)]
MIDDLE = LOCAL + [(x+4, y+4) for x, y in LOCAL] + [(2, 4), (6, 0)]
INPUTS = (0, 1, 1, 4, 5, 5)
OUTPUTS = (2, 3, 3, 6, 7, 7)


def physical_rows():
    attainable = set()
    for signs in product((-1, 1), repeat=len(MIDDLE)):
        div = [0]*8
        for (u, v), s in zip(MIDDLE, signs):
            div[u] += s
            div[v] -= s
        attainable.add(tuple(x % 3 for x in div))
    owners = INPUTS + OUTPUTS
    leaves = [mask_where(v in pair for v in owners) for pair in ((1, 3), (5, 7))]
    full = (1 << 12) - 1
    missing = []
    total = path_rows = 0
    for row in range(full):
        if not (row < (full ^ row) and balanced_on(row, full)):
            continue
        total += 1
        demand = [0]*8
        for i, v in enumerate(owners):
            demand[v] -= 1 if row >> i & 1 else -1
        extends = tuple(x % 3 for x in demand) in attainable
        if not extends:
            missing.append(row)
        if all(not balanced_on(row, leaf) for leaf in leaves):
            assert extends
            path_rows += 1
    assert (total, len(missing), ternary_rank(missing, 12)) == (683, 168, 11)
    assert not any(all(balanced_on(r, s) for r in missing) for s in range(1, full))
    return path_rows


def check_hosts():
    # Contract both entire end caps for this enumeration. The two cap cut
    # estimates are separate, so only a physical middle singleton can have width 5.
    macro = MIDDLE + [(8, j) for j in INPUTS] + [(j, 9) for j in OUTPUTS] + [(8, 9)]
    tight = []
    for mask in range(1, 1023):
        inside = {i for i in range(10) if mask >> i & 1}
        width = sum((u in inside) != (v in inside) for u, v in macro)
        tiny = min((inside, set(range(10)) - inside), key=len)
        assert width >= (5 if len(tiny) == 1 and max(tiny) < 8 else 6)
        if 8 in inside and 9 not in inside and width == 7:
            net = sum((u in inside) - (v in inside) for u, v in macro[:-1])
            if net == 6:
                tight.append(inside)
    assert tight == [{8}, set(range(9))]
    for blocks in (0, 1, 2, 5, 16):
        n, old, _ = host(blocks, tetrahedron=True)
        cap = [(u, v) for u, v in old if u < n and v < n]
        ordinary = (1, 2, 4, 5, 6, 7)
        private = cap + [(n+v, n+u) for u, v in cap]
        private += [(i, 2*n+j) for i, j in zip(ordinary, INPUTS)]
        private += [(2*n+j, n+i) for i, j in zip(ordinary, OUTPUTS)]
        private += [(2*n+i, 2*n+j) for i, j in MIDDLE]
        graph = private + [(n+8, 8)]
        deg = Counter(v for e in graph for v in e)
        assert len(deg) == 2*n+8 and set(deg.values()) == {5}
        assert len({tuple(sorted(e)) for e in graph}) == len(graph)
        div = Counter(u for u, _ in private)
        div.subtract(v for _, v in private)
        assert all(x % 3 == 0 for x in div.values())
        seen, stack = {8}, [8]
        while stack:
            i = stack.pop()
            for u, v in private:
                if u == i and v not in seen:
                    seen.add(v)
                    stack.append(v)
        assert n+8 in seen
    return 1022


if __name__ == "__main__":
    expected = ({1: 71, 2: 19}, {1: 523, 2: 2}, {1: 2512})
    for k, counts in zip((4, 5, 6), expected):
        results = rank_three_profiles(k)
        assert results == counts
        print(f"{k} wires: {results.get(1, 0)} one-bridge and {results.get(2, 0)} two-bridge profiles")
    print(f"{arbitrary_width_zero_sums()} one-interface zero-sum profiles at k=2r+2")
    triples, quartets = four_wire_obstructions()
    print(f"4 wires: {triples} triples need two bridges, {quartets} quartets evade all trees")
    path_rows = physical_rows()
    macro_cuts = check_hosts()
    print(f"683 physical rows, 168 missing, rank 11, {path_rows} lifted path rows; "
          f"{macro_cuts} end-contracted cuts, 5 simple quintic hosts")
