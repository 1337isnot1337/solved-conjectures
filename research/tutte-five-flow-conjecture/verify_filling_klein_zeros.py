"""Independent physical checks on the two pentagons and spoke matching of Petersen."""

from collections import Counter
from functools import lru_cache
from itertools import product

from verify_all_four_sheet_decompositions import BASE_SHEETS, build, verify_tuple
from verify_four_compatible_sections import compatible_tuples, ring_currents
from verify_unshifted_zero_supports import oriented_circuits, subsets


OUTER = list(range(5))
INNER = [0, 2, 4, 1, 3]
PAIRS = [(r[i], r[(i+1) % 5]) for r in (OUTER, [5+x for x in INNER]) for i in range(5)]
PAIRS += [(i, i+5) for i in range(5)]
EDGES = {1 << i: ends for i, ends in enumerate(PAIRS)}
ALL = sum(EDGES)
F = (1 << 10)-1
M = ALL ^ F
STARS = [sum(e for e, pair in EDGES.items() if u in pair) for u in range(10)]


@lru_cache(None)
def directions(support):
    circuits = oriented_circuits(support, EDGES, STARS)
    return [sum(orient) for orient in product(*circuits)]


@lru_cache(None)
def sections(w, positive, z):
    # Independently run both ring walks for all permitted spoke rows.
    allowed = []
    for i in range(10, 15):
        bit = 1 << i
        if w & bit:
            allowed.append((-1, 1))
        else:
            allowed.append((0, 2 if positive & bit else -2))
    g = tuple(0 if not (z >> i & 1) else 1 if positive >> i & 1 else -1
              for i in range(15))
    target = tuple((10 if i < 10 else 0) + 2*x for i, x in enumerate(g))
    centers = [2 + (w >> i & 1) for i in range(10)]
    rows = []
    for spokes in product(*allowed):
        upper = ring_currents(spokes, range(1, 5))
        lower = ring_currents([-spokes[i] for i in INNER], range(1, 5))
        for a, b in product(upper, lower):
            rim = a+b
            if all(abs(x-c) == 1 for x, c in zip(rim, centers)):
                rows.append(rim+spokes)
    tuples = list(compatible_tuples(rows, target))
    assert tuples
    return g, target, rows, tuples


@lru_cache(None)
def is_connected(shore):
    reached = shore & -shore
    while True:
        old = reached
        for u, v in PAIRS:
            pair = (1 << u) | (1 << v)
            if reached & pair:
                reached |= pair & shore
        if old == reached:
            return reached == shore


def witness(rows, row_ids, target, b):
    baseline = next(rows[i] for i in row_ids
                    if all(rows[i][j] == 3 for j in range(10) if (b >> j) & 1))
    arcs = []
    for j, (u, v) in enumerate(PAIRS):
        delta = (target[j]-4*baseline[j])//2
        if delta:
            arcs.append((j, u if delta > 0 else v, v if delta > 0 else u, abs(delta)))
    for shore in range(1, (1 << 10)-1):
        out = [(j, x) for j, u, v, x in arcs if shore >> u & 1 and not shore >> v & 1]
        back = [(j, x) for j, u, v, x in arcs if shore >> v & 1 and not shore >> u & 1]
        if len(back) != 1 or sum(bool(b >> j & 1) for j, _ in out) != 2:
            continue
        if not is_connected(shore) or not is_connected(1023 ^ shore):
            continue
        profile = (tuple(sorted(x for _, x in out)), back[0][1])
        assert profile in (((1, 1), 2), ((1, 1, 1), 3))
        physical_cut = sum(edge for edge, (u, v) in EDGES.items()
                           if (shore >> u & 1) != (shore >> v & 1))
        return profile, physical_cut
    raise AssertionError('no two-pin residual cut')


def run():
    even = [z for z in subsets(ALL) if all(not ((z & s).bit_count() % 2) for s in STARS)]
    observed = Counter()
    cases = Counter()
    tuples_checked = 0
    profiles = Counter()
    certificates = {}
    for z, w in product(even, repeat=2):
        b = ALL & ~(z | w)
        if not b or b & M:
            continue
        y = F ^ w
        canonical = False
        for positive in directions(z):
            g, target, rows, tuples = sections(w, positive, z)
            costs = []
            row_ids = set()
            full_rows = set()
            for members in tuples:
                tuples_checked += 1
                successful = []
                for j in members:
                    fused = [(x + 2*t + (2 if i < 10 else 0)) % 5
                             for i, (x, t) in enumerate(zip(rows[j], g))]
                    holes = sum(1 << i for i, x in enumerate(fused) if not x)
                    assert not holes & ~b
                    successful.append(b ^ holes)
                    costs.append(holes.bit_count())
                    row_ids.add(j)
                    if not holes:
                        full_rows.add(rows[j])
                assert sum(successful) == b
                assert sum(x.bit_count() for x in successful) == b.bit_count()
            assert min(costs) <= (3*b.bit_count())//4
            cases[b.bit_count(), bool(full_rows)] += 1
            if b.bit_count() == 2 and not full_rows:
                profile, cut = witness(rows, row_ids, target, b)
                profiles[profile] += 1
                certificates[z, w, positive] = cut

            for forwards in directions(y):
                allowed = not (forwards & b) and not ((y ^ forwards) & positive & F & ~w)
                f = tuple((2 if i < 10 else 0)
                          + (0 if not (y >> i & 1) else 1 if forwards >> i & 1 else -1)
                          for i in range(15))
                assert allowed == (f in full_rows)
                canonical |= allowed
        observed[b.bit_count(), canonical] += 1
    assert observed == {(1, True): 170, (1, False): 10,
                        (2, True): 70, (2, False): 170,
                        (3, True): 60, (3, False): 360, (4, False): 120}
    assert cases == {(1, True): 520, (2, False): 300, (2, True): 180,
                     (3, False): 880, (3, True): 120, (4, False): 240}
    assert profiles == {((1, 1, 1), 3): 170, ((1, 1), 2): 130}
    assert tuples_checked == 4040
    paired_cuts = 0
    for (z, w, positive), cut in certificates.items():
        for other in [(z, w, z ^ positive), (z, w ^ z, positive)]:
            if other in certificates:
                diagonal = cut & certificates[other]
                assert diagonal.bit_count() + (diagonal & ~(F & z)).bit_count() <= 8
                paired_cuts += 1
    assert paired_cuts == 520
    print('Coordinate pairs by (zero count, canonical success):', dict(sorted(observed.items())))
    print('Oriented data by (zero count, one-sheet success):', dict(sorted(cases.items())))
    print('Two-pin profiles:', dict(profiles))
    print('Opposite-orientation or changed-coordinate physical bond comparisons:', paired_cuts)
    print('Compatible unordered physical decomposition occurrences:', tuples_checked)


def weighted_sharpness():
    edges = build()
    rows = verify_tuple(edges, BASE_SHEETS)
    selected = [i for i, e in enumerate(edges) if e.kind == 'F' and e.u in (37, 42, 47, 52)]
    assert len(selected) == 4
    assert all(edges[i].center == 2 and not edges[i].g for i in selected)
    assert all(sum((row[i]+2) % 5 == 0 for i in selected) == 3 for row in rows)


if __name__ == '__main__':
    run()
    weighted_sharpness()
    print('54-vertex fixed data: all four sheets attain exactly three units of zero cost')
