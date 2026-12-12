"""Finite checks of the phase construction for Erdős #611.

Run with Python 3.10+ and no third-party packages. These checks are not
a proof of the asymptotic estimates. Sizes here test local mechanisms.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def bits(indices):
    mask = 0
    for i in indices:
        mask |= 1 << i
    return mask


class Graph:
    def __init__(self):
        self.adj = []

    def vertices(self, count):
        start = len(self.adj)
        self.adj.extend([0] * count)
        return tuple(range(start, start + count))

    def join(self, left, right):
        for i in left:
            for j in right:
                if i != j:
                    self.adj[i] |= 1 << j
                    self.adj[j] |= 1 << i

    def universe(self):
        return (1 << len(self.adj)) - 1

    def maximal(self, mask, universe):
        if mask & ~universe:
            return False
        dominated = mask
        for i in members(mask):
            if mask & self.adj[i]:
                return False
            dominated |= self.adj[i]
        return universe & ~dominated == 0

    def all_maximal(self, universe=None):
        """Bron-Kerbosch on the complement, with direct checks on output."""
        if universe is None:
            universe = self.universe()
        friends = [universe & ~(a | (1 << i)) for i, a in enumerate(self.adj)]

        def visit(r, p, x):
            if not (p | x):
                assert self.maximal(r, universe)
                yield r
                return
            pivot = max(members(p | x), key=lambda i: (p & friends[i]).bit_count())
            for v in members(p & ~friends[pivot]):
                bit = 1 << v
                yield from visit(r | bit, p & friends[v], x & friends[v])
                p ^= bit
                x |= bit

        result = list(visit(0, universe, 0))
        assert result and len(result) == len(set(result))
        return result


def test_seed(stats):
    # Small forests. Each depth has its own common pool of slots.
    for degree, height, roots, slots in [(2, 1, 3, 2), (2, 2, 2, 1), (3, 1, 3, 1)]:
        old = Graph()
        leaves = roots * degree**height
        old.vertices(leaves)
        below = [1 << i for i in range(leaves)]
        names = [None] * leaves
        cap = 0
        for j in range(1, height + 1):
            size = degree**j
            cap += size * slots
            for a in range(0, leaves, size):
                for slot in range(slots):
                    v, = old.vertices(1)
                    desc = ((1 << size) - 1) << a
                    for i in range(v):
                        if below[i] & desc or names[i] == (j, slot):
                            old.join([i], [v])
                    names.append((j, slot))
                    below.append(desc)

        n = len(old.adj)
        base = old.all_maximal()
        assert set(base) == {m for m in range(1 << n) if old.maximal(m, old.universe())}
        for k in [2, 3]:
            new = Graph()
            copies = [new.vertices(k) for _ in range(n)]
            for u in range(n):
                for v in members(old.adj[u]):
                    if u < v:
                        for i, j in product(range(k), repeat=2):
                            if (i == j) == (u < leaves):
                                new.join([copies[u][i]], [copies[v][j]])
            lifted = new.all_maximal()
            for independent in lifted:
                multi = [v for v in range(leaves, n)
                         if (independent & bits(copies[v])).bit_count() >= 2]
                assert not any(old.adj[v] & bits(multi) for v in multi)
                charged = 0
                for v in multi:
                    charged |= below[v]
                assert charged.bit_count() <= cap
                for v in range(leaves):
                    if (independent & bits(copies[v])).bit_count() < k - 1:
                        assert charged & (1 << v)
                assert independent.bit_count() >= k * leaves - leaves - k * cap
                stats["lifted maximal sets"] += 1
            all_sets = set(lifted)
            for original in base:
                mask = bits(w for v in members(original) for w in copies[v])
                assert mask in all_sets
                stats["full lifts"] += 1

            # Exhaustive one- and two-pin queries compared with full projection.
            for t in (1, 2):
                for choice in combinations(range(n * k), t):
                    pins = bits(choice)
                    projected = bits(i // k for i in choice)
                    if any(not s & projected for s in base):
                        assert any(not s & pins for s in all_sets)
                    stats["lift pin queries"] += 1


def test_residues(stats):
    # Also include overlaps of the coordinate sets, without building huge grids.
    for b, length, f in [(2, 9, 1), (2, 9, 41), (3, 10, 97), (4, 16, 131)]:
        modulus = length * f
        large = set(range(2 * b + 2, length - 1))
        for k in sorted(large):
            small = [2 * i for i in range(1, b + 1)]
            roles = [large] + [{i} for i in small]
            delta = [0] + [k - i for i in small]
            for original in range(k * f, (k + 1) * f):
                bins = [((original - f * u) % modulus) // f for u in delta]
                assert bins == [k, *small]
                stats["bin placements"] += 1
            for overlap in range((f - 1) // (4 * length) + 1):
                for x in range(modulus):
                    live = [((x - overlap * u) % modulus) // f in allowed
                            for allowed, u in zip(roles, delta)]
                    assert sum(live) <= 1
                    stats["cross-placement residue tests"] += 1


def test_second_separation(stats):
    # All three possible roles for the placement against which the proposed
    # extra edge is checked. For the third role use all admissible overlaps.
    for b, length, f in [(2, 9, 1), (2, 9, 41), (3, 10, 97), (4, 16, 131)]:
        mod = length * f
        large = range(2 * b + 2, length - 1)
        small = [2 * i for i in range(1, b + 1)]
        for z in range(mod):
            possible = set()
            for k, j, ov in product(large, small, range((f - 1) // (4 * length) + 1)):
                if ((z - (k - j) * ov) % mod) // f == j:
                    possible.add(j)
            if z // f in large:
                assert not possible
            assert len(possible) <= 1
            stats["second separation residues"] += 1


def test_phases(stats):
    # Two placement axes, two common leaf parts and a shared guard address.
    # The small local graphs use three colors, two leaves per color and one
    # guard per color. The guards cover at most three of the six leaves.
    for seed in range(3):
        rng = Random(seed)
        graph = Graph()
        stock = {}

        def find(key, size):
            if key not in stock:
                stock[key] = graph.vertices(size)
            return stock[key]

        placements, installed, at, guards = [], [], {}, {}
        for axis in (0, 1):
            blocks, intended = [], set()
            special = (8, 2) if axis == 0 else (2, 8)
            for x in [(8, 8), (9, 9), special]:
                k = x[axis]
                leaves, local = [], []
                for i in (1, 2, 3):
                    pair = list(find(("leaf", x, i), 2))
                    leaves.extend(pair)
                    rng.shuffle(pair)
                    y = list(x)
                    y[axis] = 2 * i
                    v, = find(("guard", tuple(y), i, k), 1)
                    graph.join([pair[0]], [v])
                    intended.add(tuple(sorted((pair[0], v))))
                    local.append(v)
                at[x] = bits(leaves)
                for old in guards.get(x, []):
                    for i, j in product(range(3), repeat=2):
                        if i != j:
                            graph.join([local[i]], [old[j]])
                guards.setdefault(x, []).append(local)
                blocks.append(tuple(leaves + local))
            placements.append(blocks)
            installed.append(intended)

        assert len(at) == 4
        assert len(stock) == 4 * 3 + 6 * 3 - 1
        controls = []
        for blocks in placements:
            universe = bits(v for block in blocks for v in block)
            real = {(x, y) for x, y in combinations(members(universe), 2)
                    if graph.adj[x] & (1 << y)}
            assert real == installed[len(controls)]
            stats["induced placements"] += 1
            controls.append([graph.vertices(1) for _ in blocks])

        # Count the worst loss at each grid point over independent guard traces.
        for x, leaves in at.items():
            vertices = bits(i for group in guards[x] for i in group)
            for trace in graph.all_maximal(vertices):
                damage = 0
                for v in members(trace):
                    damage |= graph.adj[v] & leaves
                assert damage.bit_count() <= 4
                stats["guard traces at grid points"] += 1

        stock_adj = graph.adj.copy()
        for pattern in range(8):
            graph.adj = stock_adj.copy()
            h = Graph()
            h.vertices(3)
            for e, (i, j) in enumerate(combinations(range(3), 2)):
                if pattern & (1 << e):
                    h.join([i], [j])
            h_sets = h.all_maximal()
            minimum = min(t.bit_count() for t in h_sets)
            graph.join([x[0] for x in controls[0]], [x[0] for x in controls[1]])
            phases = []
            for blocks, groups in zip(placements, controls):
                for i, g in enumerate(groups):
                    for j in members(h.adj[i]):
                        graph.join(g, groups[j])
                        graph.join(g, blocks[j])
                a = bits(v for i in range(3) for v in blocks[i] + groups[i])
                outcomes = graph.all_maximal(a)
                assert min(r.bit_count() for r in outcomes) >= 2 * minimum
                phases.append((a, outcomes))
                local = [graph.all_maximal(bits(w)) for w in blocks]
                for size in range(3):
                    for query in combinations(members(a), size):
                        pins = bits(query)
                        extra = 0
                        for i in range(3):
                            if all(t & pins for t in local[i]) or not bits(groups[i]) & ~pins:
                                extra |= 1 << i
                        if any(not t & extra for t in h_sets):
                            assert any(not t & pins for t in outcomes)
                            stats["successful controller transfers"] += 1

            # Partition the exact list by the chosen selector, including none.
            n0 = len(graph.adj)
            clique = graph.vertices(len(phases))
            selector_mask = bits(clique)
            graph.join(clique, clique)
            expected = set()
            for selector, (a, options) in zip(clique, phases):
                graph.join([selector], members(((1 << n0) - 1) & ~a))
                expected.update(t | (1 << selector) for t in options)
            found = graph.all_maximal()
            assert {r for r in found if r & selector_mask} == expected
            for outcome in found:
                if not outcome & selector_mask:
                    stats["without a selector"] += 1
                # In this test at least two leaves must survive in each
                # of at least 'minimum' grid points of one placement.
                assert sum((outcome & v).bit_count() >= 2 for v in at.values()) >= minimum
            stats["final maximal sets"] += len(found)


def test_schedule(stats):
    # An independent count of overlapping pairs of f-subsets at small scale.
    for d, f, j in [(6, 2, 1), (8, 3, 2), (12, 4, 2)]:
        exact = sum(bool(len(set(range(f)) & set(z)) >= j)
                    for z in combinations(range(d), f))
        assert exact * d**j <= comb(d, f) * comb(f, j) * f**j
        stats["subset tails"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    checks = Counter()
    test_seed(checks)
    test_residues(checks)
    test_second_separation(checks)
    test_phases(checks)
    test_schedule(checks)
    for name, count in sorted(checks.items()):
        print(f"{name} = {count:,}")
