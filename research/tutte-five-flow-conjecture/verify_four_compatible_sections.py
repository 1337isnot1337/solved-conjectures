"""Compare four-section lifting and fusion with literal conserved currents on cubic prisms."""

from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import factorial, prod


COEFFICIENTS = [(1,) + tail for tail in product(range(1, 5), repeat=3)]


def check_universal_light_coefficients():
    lights = [s for s in product((-1, 1), repeat=4) if len(set(s)) > 1]
    safe = {a for a in COEFFICIENTS if all(sum(x*y for x, y in zip(a, s)) % 5 for s in lights)}
    expected = set()
    for distinguished in range(4):
        a = tuple(2 if i == distinguished else 1 for i in range(4))
        expected.add(tuple(x * pow(a[0], -1, 5) % 5 for x in a))
    assert safe == expected and len(safe) == 4


def check_coefficients(rows, k, counts):
    columns = list(zip(*rows))
    for a in COEFFICIENTS:
        combo = tuple(sum(x*y for x,y in zip(a, col)) % 5 for col in columns)
        matching_ok = all(combo[2*k:])
        spectra = (set(combo[:k]), set(combo[k:2*k]))
        expected = prod(5-len(s) for s in spectra) if matching_ok else 0
        # Replay each permitted cyclic additive constant, independent of the spectra test.
        shifts = [tuple(all((x+c) % 5 for x in ring) for c in range(5))
                  for ring in (combo[:k], combo[k:2*k])]
        actual = sum(matching_ok and upper and lower for upper, lower in product(*shifts))
        assert actual == expected
        if actual:
            offsets = [ring.index(True) for ring in shifts]
            repaired = tuple((x+offsets[e//k]) % 5 if e < 2*k else x for e,x in enumerate(combo))
            check_conservation(repaired, k, 5)
            assert all(repaired)
        counts['coefficient prescriptions'] += 1
        counts['successful coefficient prescriptions'] += bool(actual)
        counts['coefficient and shift solutions'] += actual


def ring_currents(outward, allowed):
    """Enumerate integer currents directly from their value before the first vertex."""
    result = []
    for first in allowed:
        current = first
        row = []
        for spoke in outward:
            current -= spoke
            if current not in allowed:
                break
            row.append(current)
        else:
            if current == first:
                result.append(tuple(row))
    return result


def physical_rows(spoke_choices, rim_choices):
    """Spokes point upper to lower; both rims follow the common cyclic vertex order."""
    rows = []
    for spokes in product(*spoke_choices):
        top = ring_currents(spokes, rim_choices)
        bottom = ring_currents(tuple(-x for x in spokes), rim_choices)
        for a, b in product(top, bottom):
            rows.append(a + b + spokes)
    return rows


def check_conservation(row, k, modulus=None, lower_order=None):
    for ring, sign in enumerate((1, -1)):
        base = k * ring
        for v in range(k):
            spoke = lower_order[v] if ring and lower_order else v
            difference = row[base+v] - row[base+(v-1) % k] + sign * row[2*k+spoke]
            assert difference == 0 if modulus is None else difference % modulus == 0


def ring_centers(k, marked, first):
    """Factor centers agree across a marked vertex and change at each other vertex."""
    centers = [first]
    for v in range(1, k):
        centers.append(centers[-1] if v in marked else 5-centers[-1])
    assert (centers[0] == centers[-1]) == (0 in marked)
    return tuple(centers)


def compatible_tuples(pool, target):
    """Enumerate sorted quadruples by exact edgewise pair sums, without a flow solver."""
    pairs = defaultdict(list)
    for i, j in combinations_with_replacement(range(len(pool)), 2):
        pair_sum = tuple(x+y for x, y in zip(pool[i], pool[j]))
        pairs[pair_sum].append((i, j))
    for left, choices in pairs.items():
        right = tuple(t-x for x, t in zip(left, target))
        for i, j in choices:
            for a, b in pairs.get(right, ()):
                if j <= a:
                    yield i, j, a, b


def check_cover_thresholds(k, marked, groups, counts):
    """Compare FS4 on every directed shore with products of direct integer sections."""
    sites = sorted(marked)
    target = (1 << len(sites)) - 1
    assert len(groups) == 4
    for centers, phase_rows in groups.items():
        baseline = next(row for row in phase_rows if all(row[2*k+j] == 0 for j in sites))
        switches = []
        for v, current in enumerate(baseline[:2*k]):
            u = k*(v//k) + (v+1) % k
            switches.append((v, u) if current < centers[v] else (u, v))
        for v in range(k):
            if v not in marked:
                switches.append((v, v+k) if baseline[2*k+v] == -1 else (v+k, v))
        for directions in product((-1, 1), repeat=len(sites)):
            supports = set()
            for row in phase_rows:
                if all(row[2*k+v] in (0, 2*sign) for v, sign in zip(sites, directions)):
                    supports.add(sum(1 << i for i, v in enumerate(sites) if row[2*k+v]))
            assert 0 in supports
            marks = [(v, v+k) if sign == 1 else (v+k, v) for v, sign in zip(sites, directions)]
            cuts = []
            for shore in range(1, (1 << (2*k))-1):
                def leaves(u, v):
                    return bool(shore & (1 << u)) and not (shore & (1 << v))
                ordinary = sum(leaves(u,v) for u,v in switches)
                outgoing = sum(leaves(u,v) for u,v in marks)
                incoming = sum(leaves(v,u) for u,v in marks)
                cuts.append((incoming,outgoing,ordinary))

            at_least = exact = {0}
            for m in range(1, 5):
                at_least = {a | b for a in at_least for b in supports}
                exact = {a | b for a in exact for b in supports if not a & b}
                assert (target in at_least) == all(i <= m*(d+o) for i,o,d in cuts)
                assert (target in exact) == all(i-o <= m*d for i,o,d in cuts)
                counts['FS4 paired cover threshold tests'] += 1
                counts['FS4 at-least covers'] += target in at_least
                counts['FS4 exact covers'] += target in exact


def check_fusion(g, centers, marked, rows, k, counts):
    target = tuple((10 if e < 2*k else 0) + 2*x for e, x in enumerate(g))
    assert all(sum(row[e] for row in rows) == t for e, t in enumerate(target))
    assert all(sum(row[2*k+v] != 0 for row in rows) == 1 for v in marked)
    predicted = {e for e in range(2*k) if (centers[e], g[e]) in ((2, 1), (3, -1))}
    fused = [tuple((x+2*z) % 5 for x, z in zip(row, g)) for row in rows]
    for h in fused:
        check_conservation(h, k, 5)
        assert all(h[e] for e in range(2*k, 3*k))
        assert {e for e, value in enumerate(h) if value == 0} == predicted
    counts['tuples with common zeros'] += bool(predicted)

    shifts = []
    for ring in range(2):
        edges = range(ring*k, (ring+1)*k)
        unused = {centers[e] for e in edges if g[e] == 0}
        if len(unused) > 1:
            shifts.append(None)
            continue
        # Center 2 uses 1 and 3 on unused edges and omits 2; center 3 omits 3.
        missing = next(iter(unused), 2)
        shift = -missing % 5
        assert all((h[e]+shift) % 5 for h in fused for e in edges)
        shifts.append(shift)
        counts['one-center circuit repairs'] += 1
    if None not in shifts:
        for h in fused:
            full = tuple((x+shifts[e//k]) % 5 if e < 2*k else x for e,x in enumerate(h))
            check_conservation(full, k, 5)
            assert all(full)
        counts['tuples with both circuits repaired'] += 1
        counts['both circuits repaired from actual zeros'] += bool(predicted)


def run_prism(k):
    counts = Counter()
    even_rows = physical_rows([(-1, 0, 1)]*k, (-1, 0, 1))
    for g in even_rows:
        check_conservation(g, k)
    counts['oriented even subgraphs'] = len(even_rows)
    for mark_mask in range(1 << k):
        marked = {v for v in range(k) if mark_mask & (1 << v)}
        if (k-len(marked)) % 2:
            continue
        choices = [(-2, 0, 2) if v in marked else (-1, 1) for v in range(k)]
        direct = physical_rows(choices, (1, 2, 3, 4))
        groups = defaultdict(list)
        for row in direct:
            check_conservation(row, k)
            groups[tuple(2 if x % 2 else 3 for x in row[:2*k])].append(row)
        counts['direct integer layers'] += len(direct)
        check_cover_thresholds(k, marked, groups, counts)
        for g in even_rows:
            if any(g[2*k+v] == 0 for v in marked):
                continue
            for first, second in product((2, 3), repeat=2):
                centers = ring_centers(k, marked, first) + ring_centers(k, marked, second)
                pool = [row for row in groups[centers]
                        if all(row[2*k+v] in (0, 2*g[2*k+v]) for v in marked)]
                target = tuple((10 if e < 2*k else 0)+2*x for e,x in enumerate(g))
                found = 0
                for ids in compatible_tuples(pool, target):
                    rows = [pool[i] for i in ids]
                    check_fusion(g, centers, marked, rows, k, counts)
                    check_coefficients(rows, k, counts)
                    ordered = 24 // prod(factorial(m) for m in Counter(ids).values())
                    counts['labeled compatible decompositions'] += ordered
                    counts['unordered compatible decompositions'] += 1
                    found += 1
                assert found, (k, g, sorted(marked), centers)
                counts['all prescribed even-subgraph/phase sections lifted'] += 1
    return counts


def check_petersen_pencil():
    """Two sheets can cover every heavy edge and still fail with all circuit shifts."""
    order = (0, 2, 4, 1, 3)
    g = (0,1,0,0,-1, -1,0,1,0,0, -1,-1,1,0,1)
    rows = (
        (3,3,1,2,1, 1,3,4,4,3, -2,0,2,-1,1),
        (1,3,3,2,1, 3,3,4,2,3, 0,-2,0,1,1),
        (3,3,3,4,3, 1,1,2,2,1, 0,0,0,-1,1),
        (3,3,3,2,3, 3,3,2,2,3, 0,0,0,1,-1),
    )
    for row in (g,) + rows:
        check_conservation(row, 5, lower_order=order)
    assert len({tuple(x % 2 for x in row[:10]) for row in rows}) == 1
    for e, col in enumerate(zip(*rows)):
        assert sum(col) == (10 if e < 10 else 0) + 2*g[e]
        if 10 <= e < 13:
            assert col.count(0) == 3 and 2*g[e] in col[:2]
        elif e >= 13:
            assert set(col) <= {-1, 1}
    for i, j in [(1,t) for t in range(5)] + [(0,1)]:
        y = tuple((i*x+j*z) % 5 for x,z in zip(rows[0], rows[1]))
        if i and j in (2, 3):
            assert all(y[10:]) and set(y[:5]) == set(range(5))
        else:
            assert 0 in y[10:]
    for a in COEFFICIENTS:
        y = [sum(x*c for x,c in zip(col, a)) % 5 for col in zip(*rows)]
        if all(y[10:]) and len(set(y[:5])) < 5 and len(set(y[5:10])) < 5:
            break
    else:
        raise AssertionError('expected a repair from the full quartet')


def main():
    check_universal_light_coefficients()
    check_petersen_pencil()
    totals = Counter()
    for k in (3, 4):
        counts = run_prism(k)
        print(f'{k}-gonal prism: {dict(sorted(counts.items()))}')
        totals.update(counts)
    expected = {
        'FS4 at-least covers': 656,
        'FS4 exact covers': 520,
        'FS4 paired cover threshold tests': 880,
        'all prescribed even-subgraph/phase sections lifted': 996,
        'both circuits repaired from actual zeros': 440,
        'coefficient and shift solutions': 323762,
        'coefficient prescriptions': 105856,
        'direct integer layers': 476,
        'labeled compatible decompositions': 29920,
        'one-center circuit repairs': 1552,
        'oriented even subgraphs': 102,
        'successful coefficient prescriptions': 71914,
        'tuples with both circuits repaired': 552,
        'tuples with common zeros': 1372,
        'unordered compatible decompositions': 1654,
    }
    assert totals == expected
    print(f'total: {dict(sorted(totals.items()))}')


if __name__ == '__main__':
    main()
