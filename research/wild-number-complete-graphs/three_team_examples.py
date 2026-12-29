"""Explicit colourings with two and three exceptions at order 21."""

from collections import Counter
from itertools import combinations, permutations, product
from math import comb


def point(team, index):
    return 1 << (7 * team + index % 7)


def matching(home, index):
    u, v = sorted({0, 1, 2} - {home})
    return {point(home, index - j) | point(home, index + j) for j in (1, 2, 3)} | {
        point(u, j) | point(v, j + index) for j in range(7)
    }


def example(pairs):
    colours = [matching(h, i) for h in range(3) for i in range(7)]
    for i, (a, b) in enumerate(pairs, 1):
        c = 3 - a - b
        cycle = [point(h, j) for h, j in ((a, i), (a, -i), (c, -i),
                                           (b, -i), (b, i), (c, i))]
        for j, u in enumerate(cycle):
            edge = u | cycle[(j + 1) % 6]
            src, dst = (7 * a, 7 * b) if not j % 2 else (7 * b, 7 * a)
            colours[src].remove(edge)
            colours[dst].add(edge)
    for i, edges in enumerate(colours):
        assert len(edges) == 10 and all(e.bit_count() == 2 for e in edges)
        assert sum(edges) + (1 << i) == (1 << 21) - 1
        assert all(not (a & b) for a, b in combinations(edges, 2))
    assert len(set.union(*colours)) == comb(21, 2)
    return colours


def closed_sets(colours):
    bad = Counter()
    for i, edges in enumerate(colours):
        sets = {0, 1 << i}
        for edge in edges:
            sets.update({a | edge for a in sets})
        bad.update(sets)
    return bad


def team_choices(team, omit):
    # Canonical order for the two pairs, explicit order for visitors.
    pts = [point(team, i) for i in range(7) if i != omit]
    out = []
    for u, v in permutations(pts, 2):
        x, y, z, w = [p for p in pts if p != u and p != v]
        for p, q in ((x | y, z | w), (x | z, y | w), (x | w, y | z)):
            out.append((p, q, u, v))
    assert len(out) == 90
    return out


def wins(rows, bad):
    unions = [0]
    for r in rows:
        more = [s | r for s in unions]
        if any(s in bad for s in more):
            return False
        unions.extend(more)
    return True


def orbit_check(mates, letters, power, size):
    """Check the support of a word and its orbit on subsets of the given size."""
    points = tuple(mates[0])
    word = points
    for i in letters * power:
        word = tuple(mates[i][p] for p in word)
    moved = frozenset(p for p, x in zip(points, word) if x != p)
    assert len(moved) == size
    seen, todo = {moved}, [moved]
    while todo:
        current = todo.pop()
        for f in mates:
            nxt = frozenset(f[p] for p in current)
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    assert len(seen) == comb(len(points), size)


def inspect_teams(colours, tag):
    # Each matching fixes its missed point. A team containing it must
    # be invariant under this permutation if the colour is regular.
    mates = []
    for i, edges in enumerate(colours):
        partner = {1 << i: 1 << i}
        for edge in edges:
            x = edge & -edge
            y = edge ^ x
            partner[x], partner[y] = y, x
        mates.append(partner)
    teams = [sum(point(h, j) for j in range(7)) for h in range(3)]
    exceptions = []
    for i, f in enumerate(mates):
        parts = [teams[i // 7], *(h for h in teams if h != teams[i // 7])]
        if any(sum(f[p] for p in f if p & src) != dst
               for src, dst in zip(parts, (parts[0], parts[2], parts[1]))):
            exceptions.append(i)
    # Enumerate possible teams in any partition with at most three exceptions.
    candidates = set()
    for indices in combinations(range(21), 7):
        block = tuple(1 << i for i in indices)
        team = sum(block)
        good = sum(sum(mates[i][p] for p in block) == team for i in indices)
        if good >= 4:
            candidates.add(team)
    # A colour preserving teams of three must map T to T or one of six
    # disjoint teams. Ignore whether the six images are mutually disjoint.
    potential = 0
    for seq in combinations(range(21), 3):
        block = tuple(1 << i for i in seq)
        team = sum(block)
        counts = Counter(sum(f[p] for p in block) for f in mates)
        other = sorted((k for w, k in counts.items() if not w & team), reverse=True)
        potential = max(potential, counts[team] + sum(other[:6]))
    assert candidates == set(teams) and potential == 9
    odd = (((0, 1, 7), 10), ((0, 1, 4), 10), ((0, 1, 8), 26), ((0, 1, 18), 10),
           ((0, 1, 17), 40))
    letters, power = odd[tag]
    orbit_check(mates, letters, power, 3)
    for i, f in enumerate(mates):
        f[1 << i], f[1 << 21] = 1 << 21, 1 << i
    even = ((0, 1, 7), (0, 1, 7), (0, 1, 8), (0, 2, 7), (0, 1, 8))
    orbit_check(mates, even[tag], 77 if tag == 4 else 19, 2)
    return exceptions


def check_direct(bad):
    """Try every transversal seed and both orientations in the last example."""
    teams = [sum(point(h, j) for j in range(7)) for h in range(3)]
    for flip in (False, True):
        # A fixed side occurs this many times among the 729,000 completions
        # of any disjoint seed. Each choice of rows gives a uniform subset
        # of each residual team, independently in the three teams.
        weight = Counter()
        for i, j, k in product(range(3), repeat=3):
            if i + j + k == 0:
                continue
            a, b, c = 2*i + j, 2*j + k, 2*k + i
            if flip:
                b, c = c, b
            ways = 729000 * comb(2, i) * comb(2, j) * comb(2, k)
            den = comb(6, a) * comb(6, b) * comb(6, c)
            n, rem = divmod(ways, den)
            assert rem == 0
            weight[a, b, c] += n
        terms = []
        for side, multiplicity in bad.items():
            sizes = tuple((side & team).bit_count() for team in teams)
            if sizes in weight:
                terms.append((side, weight[sizes], multiplicity))
        bounds = []
        for seed in product(range(7), repeat=3):
            mask = sum(point(h, j) for h, j in enumerate(seed))
            direct = distinct = 729000
            for side, n, multiplicity in terms:
                if not side & mask:
                    direct -= multiplicity * n
                    distinct -= n
            if seed == (3, 2, 1):
                assert (direct, distinct) == (-37908, -15336)
            bounds.append((direct, distinct))
        assert max(x for x, _ in bounds) == -23760
        assert max(y for _, y in bounds) == -3348


def check_layout(groups, bad):
    """Hold fixed the A pairs {0,5}, {2,6} and singleton set {1,4}."""
    pairs = (point(0, 0) | point(0, 5), point(0, 2) | point(0, 6))
    fixed = [a for a in groups[0] if a[:2] == pairs]
    assert len(fixed) == 2
    direct = distinct = 16200
    count = 0
    for a, b, c in product(fixed, *groups[1:]):
        rows = (a[0] | c[2], a[1] | c[3], b[0] | a[2], b[1] | a[3],
                c[0] | b[2], c[1] | b[3])
        sides = [0]
        for row in rows:
            sides.extend([s | row for s in sides])
        losses = [bad[s] for s in sides[1:] if s in bad]
        direct -= sum(losses)
        distinct -= len(losses)
        count += not losses
    assert (direct, distinct, count) == (2943, 3186, 6960)


def main():
    # The seed is A0 B6 C1 in the first four examples, A3 B2 C1 in the last.
    for s in range(1, 6):
        switches = [(0, 1)] * s if s <= 3 else [(0, 1), (0, 2)]
        if s == 5:
            switches.append((1, 2))
        colours = example(switches)
        assert inspect_teams(colours, s - 1) == ([0, 7] if s <= 3 else [0, 7, 14])
        bad = closed_sets(colours)
        if s == 5:
            check_direct(bad)
        seed = (3, 2, 1) if s == 5 else (0, 6, 1)
        assert sum(point(h, j) for h, j in enumerate(seed)) not in bad
        groups = [team_choices(h, j) for h, j in enumerate(seed)]
        if s == 5:
            check_layout(groups, bad)
        count = 0
        for a, b, c in product(*groups):
            rows = (a[0] | c[2], a[1] | c[3], b[0] | a[2], b[1] | a[3],
                    c[0] | b[2], c[1] | b[3])
            count += wins(rows, bad)
        assert count == (269578, 266591, 287937, 243595, 250144)[s - 1]
        print("exchanges", switches, "winning completions", count, flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    main()
