"""Finite checks of the configuration counts and the Skolem construction."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb
from pathlib import Path


def digit_table():
    rows = {}
    for line in Path(__file__).with_name("construction.md").read_text().splitlines():
        fields = [x.strip() for x in line.strip("|").split("|")]
        if len(fields) == 2 and fields[0].isdigit():
            d = int(fields[0])
            row = tuple(map(int, fields[1].split(",")))
            rows[d] = row
            if d < 4:
                rows[8 - d] = tuple(8 - x for x in reversed(row))
    for d in range(9):
        assert rows[d][d] == d
        assert sorted(rows[d]) == list(range(9))
        assert sorted(i - x for i, x in enumerate(rows[d])) == list(range(-4, 5))
    return rows


DIGITS = digit_table()


def permute(ell, u, fixed):
    """A balanced base-nine permutation fixing one point."""
    if ell == 1:
        return 0
    return DIGITS[fixed % 9][u % 9] + 9 * permute(ell // 9, u // 9, fixed // 9)


def differences(triples):
    return Counter(
        t[j] - t[i]
        for block in triples
        for t in [sorted(block)]
        for j in range(3)
        for i in range(j)
    )


def incidence_pattern(triples):
    incidence = defaultdict(list)
    for i, block in enumerate(triples):
        for v in block:
            incidence[v].append(i)
    assert len(incidence) == 2 * len(triples) + 1

    seen = set()

    def reconstruct(v, parent=-1):
        children = []
        for i in incidence[v]:
            if i != parent:
                assert i not in seen
                seen.add(i)
                children.append(
                    tuple(sorted(reconstruct(w, i) for w in triples[i] if w != v))
                )
        return tuple(sorted(children))

    actual = tuple(t for t in reconstruct(0) if t != ((), ()))
    assert len(seen) == len(triples)
    return actual


def check_incidence(triples, pattern):
    assert incidence_pattern(triples) == pattern


def decoration_counts(limit):
    rooted = [1]
    types = []
    for n in range(1, limit + 2):
        j = n - 1
        pairs = sum(rooted[i] * rooted[j - i] for i in range(j + 1))
        if j % 2 == 0:
            pairs += rooted[j // 2]
        types.append(pairs // 2)
        rooted.append(multisets(types)[-1])
    return rooted, types, multisets(types[1:])


def multisets(types):
    coeff = [1] + [0] * len(types)
    for size, count in enumerate(types, 1):
        old = coeff[:]
        for t in range(1, len(types) // size + 1):
            choices = comb(count + t - 1, t)
            for i in range(len(coeff) - t * size):
                coeff[i + t * size] += choices * old[i]
    return coeff


def standard_counts(limit):
    trees = [1]
    for _ in range(limit):
        trees.append(multisets(trees)[-1])
    types = []
    for n in range(1, limit + 1):
        pairs = sum(trees[i] * trees[n - i] for i in range(n + 1))
        if n % 2 == 0:
            pairs += trees[n // 2]
        types.append(pairs // 2)
    return multisets(types)


def grow(root, hub=False):
    """Insert one triangle, using a new vane if the attachment is at the hub."""
    empty_pair = ((), ())
    extra = ((), (empty_pair,)) if hub else empty_pair
    yield tuple(sorted(root + (extra,)))
    for i, vane in enumerate(root):
        for corner in (0, 1):
            for replacement in grow(vane[corner]):
                new = tuple(sorted((replacement, vane[1 - corner])))
                yield tuple(sorted(root[:i] + (new,) + root[i + 1 :]))


def profile_counts(limit):
    """Classify a branch by the possible connections to its parent."""
    opened, neutral, forced = [1], [0], [0]
    branches, roots = [], [1]

    def product_term(x, y):
        return sum(a * b for a, b in zip(x, reversed(y)))

    def unordered_pair(x):
        diagonal = x[len(x) // 2] if len(x) % 2 else 0
        return (product_term(x, x) + diagonal) // 2

    for _ in range(limit):
        a = unordered_pair(opened) + product_term(opened, neutral)
        b = product_term(opened, forced)
        c = unordered_pair(neutral) + product_term(neutral, forced)
        branches.append(a + b)
        ready = multisets(branches)[-1]
        roots.append(ready)
        opened.append(a)
        neutral.append(ready - a)
        forced.append(c)
    return multisets([unordered_pair(roots[: j + 1]) for j in range(1, limit + 1)])


def geometry(pattern):
    triangles = []
    incident = defaultdict(list)

    def descend(v, branches):
        for left, right in branches:
            a = 2 * len(triangles) + 1
            tri = (v, a, a + 1)
            for x in tri:
                incident[x].append(len(triangles))
            triangles.append(tri)
            descend(a, left)
            descend(a + 1, right)

    descend(0, pattern)
    return triangles, incident


def paths(triangles, incident):
    """Choose one private corner or one outgoing link per pendant."""
    pendants = [j for j, tri in enumerate(triangles) if 0 not in tri]
    free = {
        j: next((v for v in triangles[j] if len(incident[v]) == 1), None)
        for j in pendants
    }
    bad = [j for j in pendants if free[j] is None]
    succ = {}
    used = set()

    def choose(remaining):
        if not remaining:
            return True
        j = remaining[0]
        for v in triangles[j]:
            if len(incident[v]) != 2:
                continue
            k = sum(incident[v]) - j
            if k not in free or k in used or succ.get(k) == j:
                continue
            succ[j] = k
            used.add(k)
            if choose(remaining[1:]):
                return True
            del succ[j]
            used.remove(k)
        return False

    if not choose(bad):
        return None
    chains = []
    for j in pendants:
        if j in used:
            continue
        path = [j]
        while path[-1] in succ:
            path.append(succ[path[-1]])
        chains.append(path)
    assert sum(map(len, chains)) == len(pendants)
    return sorted(chains, key=min)


def distance_pair(c, ell, v, special=None):
    if special:
        h, d = special
        w, x = divmod(v, h)
        u = h * ((2 * w + 1) % (ell // h)) + permute(h, x, d)
    else:
        u = (2 * v + 1) % ell
    assert 0 <= v < ell and 0 <= u < ell
    return c + 1 + ell + u, c + 1 + v


def verify_pattern(pattern, m):
    triangles, incident = geometry(pattern)
    chains = paths(triangles, incident)
    if chains is None:
        return 0
    labels = {0: 0}
    used = {}
    auxiliary = []
    pivot = set()
    layers = []
    h = 1
    while h < 2 * m + 1:
        h *= 9
    k = (h * 9**m - 1) // 2

    def high(d):
        return 3 * k + 1 - d

    def basic(a, b):
        return (0, high(a), high(b))

    def take(pair):
        a, b = pair
        i = a - b
        assert 1 <= b < a <= 2 * k and 1 <= i <= k and i not in used
        used[i] = pair
        return i

    ell = 1
    while ell < h:
        layers.append((ell - 1, ell, None))
        ell *= 3
    first = (distance_pair(c, l, v) for c, l, _ in layers for v in range(l))
    for j in incident[0]:
        a, b = next(first)
        take((a, b))
        labels.update(zip(triangles[j], basic(a, b)))

    for path in chains:
        r = len(path)
        old = [(j, v) for j in path for v in triangles[j] if v in labels]
        assert len(old) == 1
        root, vertex = old[0]
        d = high(labels[vertex])
        assert 1 <= d < h
        s = r - path.index(root) - 1
        L = 9 if s == 1 else 3**s
        w = L // (2**s) * 2**s
        target = L * h
        indices = [w * h // (2**s) * 2**i for i in reversed(range(r))]
        stage = [h * 3**j for j in range(2 * r)]
        levels = {i: next(l for l in stage if 2 * i < 3 * l) for i in indices}
        assert list(levels.values()).count(target) == 1
        assert levels[indices[path.index(root)]] == target
        needed = sorted(set(levels.values()) - {target})
        donors = stage[-len(needed) :] if needed else []
        assert not (set(donors) & set(levels.values()))
        order = [target] + [v for t in zip(donors, needed) for v in t]
        order += [l for l in stage if l not in order]
        assert sorted(order) == stage
        offset = {}
        c = h - 1
        for l in order:
            offset[l] = c
            layers.append((c, l, (h, d) if l == target else None))
            c += 2 * l
        assert c == h * 9**r - 1
        for pos, (j, i) in enumerate(zip(path, indices)):
            l = levels[i]
            if j == root:
                a, b = distance_pair(offset[l], l, (w - 1) * h + d, (h, d))
                assert b - i == d
            else:
                a, b = distance_pair(offset[l], l, (i - 1) % l)
                p = b - i
                donor = order[order.index(l) - 1]
                u = p - offset[donor] - donor - 1
                v = ((u - 1) * pow(2, -1, donor)) % donor
                x, y = distance_pair(offset[donor], donor, v)
                assert x == p
                aux = take((x, y))
                auxiliary.append((0, aux, high(y)))
            assert take((a, b)) == i
            pivot.add(i)
            tri = set(triangles[j])
            if pos:
                (prev,) = tri & set(triangles[path[pos - 1]])
                assert labels[prev] == 2 * i
                tri.remove(prev)
            if pos + 1 < r:
                (child,) = tri & set(triangles[path[pos + 1]])
            else:
                child = next(v for v in tri if len(incident[v]) == 1)
            assert child not in labels
            labels[child] = i
            tri.remove(child)
            v = vertex if j == root else min(tri)
            assert v not in labels or labels[v] == high(b - i)
            labels[v] = high(b - i)
            tri.remove(v)
            if not pos:
                (z,) = tri
                assert z not in labels
                labels[z] = high(b)
            block = sorted(labels[v] for v in triangles[j])
            assert block == [i, 2 * i if pos else high(b), high(b - i)]
        h *= 9**r

    assert len(labels) == len(set(labels.values())) == len(incident)
    assert len({d for p in used.values() for d in p}) == 2 * len(used)
    assert len(pivot) == m and h == 2 * k + 1
    assert {used[i][1] - i for i in pivot}.isdisjoint({used[i][0] for i in pivot})
    blocks = [tuple(labels[v] for v in tri) for tri in triangles] + auxiliary
    assert differences(blocks) == differences(basic(*z) for z in used.values())
    assert all(0 <= x <= 3 * k for block in blocks for x in block)
    check_incidence(blocks, pattern)
    if m <= 3:
        all_pairs = {
            distance_pair(c, ell, v, special)
            for c, ell, special in layers
            for v in range(ell)
        }
        assert set(used.values()) <= all_pairs
        complete = blocks + [basic(*p) for p in all_pairs - set(used.values())]
        assert len(complete) == k
        assert len(set().union(*complete)) == 2 * k + 1
        assert differences(complete) == Counter(range(1, 3 * k + 1))
    return 1 if all(len(path) == 1 for path in chains) else 2


def quarter_examples():
    """One representative of each pattern at n=4m for m=1..4."""
    # The first word gives a_1,...,a_n. Each P:S shifts the indices
    # in P, using the second base form exactly on S. All digits are
    # base 32, and a dash denotes an empty set.
    data = """
7231 2:-
E4D82531 25:- 45:- 14:- 15:-
3E6KID172CA5 278:-
NG4F3E612CA5 379:36B
3GK9J1862CA5 129:1234C
D4GKI3172CA5 279:49 678:- 267:- 167:- 189:12489 789:- 679:- 689:268C
184SQ6KHFDB9G53E 1236:1236
486P2HFKL1DJEC3G 2567:24E
SN264F1MB7DJEC3G 456A:-
62KP59LM81DJEC3G 156A:125679A 256A:1A 256A:156A 369A:-
4KP629NL81DJEC3G 569A:58 3569:68C 356A:358E 569A:8A 246A:28AD 569A:- 246A:2D 369A:68C 569A:58AE 569A:568CE 569A:5E 459A:- 469A:8A 469A:- 349A:-
S564KHF2L1DJEC3G 167A:- 1567:-
T4KL5M2781DJEC3G 3789:7EG 3589:- 379A:7EG
MS45K2AL61DJEC3G 1479:-
K26P5MN781DJEC3G 258A:357A 125A:356A
S5K642FHL1DJEC3G 2456:2458D 456A:5D 456A:569CD 456A:59 456A:6CD 456A:-
URP6L75BNE489231 1235:-
U9QOM6P5EA478231 1345:-
"""
    found = defaultdict(set)
    for line in data.strip().splitlines():
        a, *rows = line.split()
        n = len(a)
        pos = {i: int(x, 32) for i, x in enumerate(a, 1)}
        assert {v for i, x in pos.items() for v in (x, x + i)} == set(
            range(1, 2 * n + 1)
        )
        for row in rows:
            p, s = row.split(":")
            pivots = {int(x, 32) for x in p}
            second = {int(x, 32) for x in s if x != "-"}
            assert len(pivots) == n // 4 and second <= set(pos)
            assert all(pos[i] + 2 * i <= 2 * n for i in pivots)
            if n == 4:
                assert pivots == {i for i in pos if pos[i] + 2 * i <= 2 * n}
            assert {pos[i] + 2 * i for i in pivots}.isdisjoint(pos[i] for i in pivots)
            blocks = []
            for i, x in pos.items():
                c = i if i in pivots else 0
                blocks.append((c, c + (i if i in second else n + x), c + n + x + i))
            assert differences(blocks) == Counter(range(1, 3 * n + 1))
            assert all(0 <= x <= 3 * n for block in blocks for x in block)
            found[n // 4].add(incidence_pattern(blocks))
    patterns = {()}
    for m in range(1, 5):
        patterns = {new for old in patterns for new in grow(old, hub=True)}
        assert found[m] == patterns


def exclude_star(m):
    """No way to have exactly m available pivots and a common corner."""
    n = 4 * m

    def finish(left, free):
        if not left:
            return True
        i, *rest = left
        return any(
            a in free and a + i in free and finish(rest, free - {a, a + i})
            for a in range(2 * n - 2 * i + 1, 2 * n - i + 1)
        )

    for c in range(1, 2 * n + 1):
        # A common high label n+c forces each shifted endpoint.
        # At most one index can reach it instead via 2i.
        doubled = [(n + c) // 2] if c <= n and c % 2 == 0 else []
        for exceptional in [0] + doubled:
            eligible = [i for i in range(1, (c + 1) // 2) if i != exceptional]
            for chosen in combinations(eligible, m - bool(exceptional)):
                fixed = {a for i in chosen for a in (c - 2 * i, c - i)}
                if len(fixed) < 2 * len(chosen):
                    continue
                remaining = [
                    i for i in range(1, n + 1) if i not in chosen and i != exceptional
                ]
                starts = range(1, 2 * n - 2 * exceptional + 1) if exceptional else [0]
                for x in starts:
                    extra = {x, x + exceptional} if exceptional else set()
                    if extra & fixed or c in extra:
                        continue
                    free = set(range(1, 2 * n + 1)) - fixed - extra
                    assert not finish(remaining, free)


def exclude_split():
    """At n=12 exclude the type with one and two pendants on one vane."""
    n = 12
    pos = {}

    def sequences(i, free, pivots):
        if len(pivots) > 3:
            return
        if i > n:
            if len(pivots) == 3:
                yield pivots
            return
        for x in sorted(free):
            if x + i in free:
                pos[i] = x
                added = [i] if x + 2 * i <= 2 * n else []
                yield from sequences(i + 1, free - {x, x + i}, pivots + added)

    total = 0
    for pivots in sequences(1, set(range(1, 2 * n + 1)), []):
        total += 1
        for alt in product((False, True), repeat=3):
            blocks = [
                {i, 2 * i if b else n + pos[i] + i, n + pos[i] + 2 * i}
                for i, b in zip(pivots, alt)
            ]
            if len(set.union(*blocks)) != 8:
                continue
            for j in set(pos) - set(pivots):
                for x in (j, n + pos[j]):
                    y = n + pos[j] + j
                    if all(len(b & {x, y}) == 1 for b in blocks):
                        assert sorted(sum(v in b for b in blocks) for v in (x, y)) != [
                            1,
                            2,
                        ]
    assert total == 31


if __name__ == "__main__":
    rooted, vane, stable = decoration_counts(10)
    assert rooted[:11] == [1, 1, 2, 5, 13, 37, 111, 345, 1105, 3624, 12099]
    assert vane == [1, 1, 3, 7, 21, 60, 189, 595, 1948, 6455, 21804]
    assert stable == [1, 1, 4, 11, 38, 119, 409, 1373, 4764, 16542, 58228]
    standard = standard_counts(10)
    mixed = profile_counts(10)
    assert standard == [1, 1, 4, 10, 32, 87, 262, 744, 2186, 6304, 18371]
    assert mixed == [1, 1, 4, 11, 38, 118, 404, 1346, 4639, 15977, 55787]
    quarter_examples()
    exclude_star(2)
    exclude_split()
    exclude_star(4)
    print("Quarter-order checks passed for m=1 through 4.", flush=True)
    patterns = {()}
    for m in range(1, 10):
        patterns = {new for old in patterns for new in grow(old, hub=True)}
        counts = Counter(verify_pattern(x, m) for x in patterns)
        assert (len(patterns), counts[1], counts[1] + counts[2]) == (
            stable[m],
            standard[m],
            mixed[m],
        )
        print(
            f"m={m}: all {stable[m]}, standard {standard[m]}, mixed {mixed[m]}",
            flush=True,
        )
