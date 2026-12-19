"""Check prism cut certificates and construct both physical flows on lifted rings."""

from itertools import product
from random import Random

from verify_two_site_dipole_correlations import flows


PRISM = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
         (0, 3), (1, 4), (2, 5))
ODD = (0, 1, -3, 3, -1)
RIGID = ((1, -3, 3, 3, -3, 1, -3, -1, -1),
         (1, 3, -3, 3, 1, -3, 1, 3, 1))
FLEXIBLE = (-1, 1, -3, 1, -1, 3, 3, 3, -1)


def signs(n, edges, row):
    divergences = [0] * n
    for (u, v), value in zip(edges, row):
        current = ODD[value % 5]
        assert current
        divergences[u] += current
        divergences[v] -= current
    assert len(row) == len(edges) and all(abs(a) == 5 for a in divergences)
    return tuple(a // 5 for a in divergences)


def check_prism():
    native = [(ODD[row[0]], signs(6, PRISM, row))
              for row, _ in flows(6, PRISM, [0] * 6)]
    for row in RIGID:
        planted = signs(6, PRISM, row)
        assert {residue for residue, chi in native if chi == planted} == {1}
    assert signs(6, PRISM, RIGID[0]) != signs(6, PRISM, RIGID[1])
    # An exact minimum over all native signings on arbitrarily long one-channel rings.
    m = 4
    for pattern in product(range(2), repeat=2 * m):
        planted = [tuple((1 if j < m else -1) * value
                         for value in signs(6, PRISM, RIGID[which]))
                   for j, which in enumerate(pattern)]
        distances = []
        for through in (-3, -1, 1, 3):
            distances.append(sum(min(sum(a != b for a, b in zip(chi, target))
                                     for residue, chi in native if residue == through)
                                 for target in planted))
        assert min(distances) == 2 * m
    return len(native)


def make_ring(m, channels, seed):
    rng = Random(seed)
    cells = 2 * m
    edges, labels = [], []
    n = 6 * cells * channels
    def site(layer, vertex, sheet):
        return (layer * channels + sheet) * 6 + vertex

    def add(u, v, label):
        edges.append((u, v))
        labels.append(label)

    # First choose the lift and follow a single flexible path across the negative half.
    image = {}
    for layer, which in product(range(cells), range(9)):
        perm = list(range(channels))
        rng.shuffle(perm)
        image[layer, which] = perm
    trace = set()
    sheet = 0  # output sheet just before the A-to-B transition
    first_sheet = sheet
    for layer in range(m, cells):
        sheet = image[layer - 1, 0][sheet]
        for which in (1, 2):
            trace.add((layer, which, sheet))
            sheet = image[layer, which][sheet]
        trace.add((layer, 0, sheet))
    last_sheet = sheet
    for layer in range(cells):
        for which, (u, v) in enumerate(PRISM[1:], 1):
            for j, k in enumerate(image[layer, which]):
                add(site(layer, u, j), site(layer, v, k), ('cell', layer, which, j))

    designated = []
    transition_sites = {}
    for layer in range(cells):
        initial_sites = n
        nxt = (layer + 1) % cells
        is_transition = layer in (m - 1, cells - 1)
        keep = first_sheet if layer == m - 1 else last_sheet
        midpoints = []
        for j, k in enumerate(image[layer, 0]):
            u, v = site(layer, 0, j), site(nxt, 1, k)
            if not is_transition:
                add(u, v, ('seam', layer, j))
            elif j == keep:
                designated.append(len(edges))
                add(u, v, ('designated', layer))
            else:
                middle = n
                n += 1
                midpoints.append(middle)
                add(u, middle, ('half', layer))
                add(middle, v, ('half', nxt))
        rng.shuffle(midpoints)
        for start in range(0, len(midpoints), 5):
            a, b, c = n, n + 1, n + 2
            n += 3
            for u, v in zip(midpoints[start:start + 5], (a, a, b, c, c)):
                add(u, v, ('tree', layer, 1))
            add(a, b, ('tree', layer, 2))
            add(c, b, ('tree', layer, 2))
        if is_transition:
            transition_sites[layer] = set(range(initial_sites, n))
    assert len(designated) == 2

    def phase(layer):
        return 1 if layer < m else -1

    def make_row(pattern, ordinary):
        physical, row = [], []
        for i, ((u, v), label) in enumerate(zip(edges, labels)):
            kind, layer, *other = label
            base = phase(layer)
            if kind == 'cell':
                which, sheet = other
                value = base * RIGID[pattern[layer]][which]
                if ordinary and base == -1:
                    value = FLEXIBLE[which] + 2 * ((layer, which, sheet) in trace)
            elif kind == 'seam':
                value = base + 2 * (ordinary and (layer, 0, other[0]) in trace)
            elif kind == 'half':
                value = base
            elif kind == 'tree':
                value = 2 * base * other[0]
            else:
                assert kind == 'designated'
                if not ordinary:
                    middle = n + designated.index(i)
                    physical.extend(((u, middle), (middle, v)))
                    row.extend((base, -base))
                    continue
                value = 1
            physical.append((u, v))
            row.append(value)
        if not ordinary:
            physical.append((n + 1, n))
            row.append(3)
        return physical, row

    baseline, row = make_row([0] * cells, True)
    assert baseline == edges
    ordinary = signs(n, edges, row)
    seen = set()
    extrema_by_frozen = {}
    lower = ({0, 2, 3, 5}, {0, 3})

    def slack(shore, chi, flip):
        width = sum((u in shore) != (v in shore) for u, v in edges)
        return (3 * width - 5 * flip * sum(chi[u] for u in shore)) // 2
    for pattern in product(range(2), repeat=cells):
        augmented, row = make_row(pattern, False)
        planted = signs(n + 2, augmented, row)
        assert planted[-2:] == (-1, 1)
        assert sum(planted[:n]) == 0
        assert sum(a != b for a, b in zip(ordinary, planted)) >= m
        seen.add(planted[:n])
        extrema = []
        for layer, flip in ((m - 1, 1), (cells - 1, -1)):
            nxt = (layer + 1) % cells
            shore = set(transition_sites[layer])
            for sheet in range(channels):
                shore.update(site(layer, v, sheet) for v in lower[pattern[layer]])
                shore.update(site(nxt, v, sheet) for v in set(range(6)) - lower[pattern[nxt]])
            assert slack(shore, planted, flip) == -1
            if channels == 1:
                vertices = sorted(shore)
                smallest = set(shore)
                for mask in range(1 << len(vertices)):
                    subset = {u for k, u in enumerate(vertices) if mask >> k & 1}
                    if slack(subset, planted, flip) == -1:
                        smallest &= subset
                assert len(smallest) >= 4
                extrema.append(frozenset(smallest))
        frozen = (pattern[0], pattern[m - 1], pattern[m], pattern[-1])
        if extrema:
            assert extrema_by_frozen.setdefault(frozen, extrema) == extrema
    assert len(seen) == 4 ** m
    if n <= 12:
        widths = [sum(((s >> u) ^ (s >> v)) & 1 for u, v in edges) for s in range(1 << n)]
        for chi in seen:
            pos = sum(1 << i for i, sign in enumerate(chi) if sign == 1)
            assert min(3 * width - 5 * (2 * (s & pos).bit_count() - s.bit_count())
                       for s, width in enumerate(widths)) == -2
    return n, len(seen)


if __name__ == '__main__':
    print('Prism flows:', check_prism(), 'one-channel exact distances:', 256)
    for m, channels in ((1, 1), (3, 1), (2, 6), (4, 11)):
        n, sectors = make_ring(m, channels, 721)
        print(f'{2*m} cells, {channels} channels, {n} native sites, {sectors} restored signings')
