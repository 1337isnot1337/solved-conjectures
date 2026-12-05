"""Compare binary-relation projection for all coefficients with literal four-sheet flows."""

from collections import Counter, defaultdict
from itertools import permutations, product

from verify_four_compatible_sections import compatible_tuples, ring_currents


COEFFICIENTS = [a for a in product(range(5), repeat=4)
                if next((x for x in a if x), 0) == 1]
PAIRS = [m for m in range(16) if m.bit_count() == 2]


def components(nodes, links):
    """Solve XOR offsets and return (component, offset) at each physical edge."""
    adjacent = defaultdict(list)
    for a, b, d in links:
        adjacent[a].append((b, d))
        adjacent[b].append((a, d))
    label = {}
    number = 0
    for start in nodes:
        if start in label:
            continue
        stack = [start]
        label[start] = (number, 0)
        while stack:
            a = stack.pop()
            for b, d in adjacent[a]:
                want = (number, label[a][1] ^ d)
                if b not in label:
                    label[b] = want
                    stack.append(b)
                elif label[b] != want:
                    return None
        number += 1
    return label


def models(edges, X):
    sockets = defaultdict(list)
    for e, (a, b) in enumerate(edges):
        sockets[a].append((e, 0, X[e]))
        sockets[b].append((e, 1, 4-X[e]))
    through = []
    odd_links = []
    ends = defaultdict(list)
    for half in sockets.values():
        odd = [h for h in half if h[2] & 1]
        balanced = [h for h in half if h[2] == 2]
        assert len(half) == 3 and sum(h[2] for h in half) % 4 == 0
        if len(balanced) == 2:
            a, b = balanced
            through.append((a[0], b[0], 1 ^ a[1] ^ b[1]))
        if len(odd) == 2:
            a, b = odd
            hinge = balanced[0][0] if balanced else None
            odd_links.append((a[0], b[0], hinge))
            if balanced:
                e, reverse, _ = balanced[0]
                ends[e].append((a[0], reverse ^ (a[2] == 1)))

    evens = components([e for e, x in enumerate(X) if x == 2], through)
    assert evens is not None
    terminals = defaultdict(list)
    for e, endpoints in ends.items():
        part, complement = evens[e]
        terminals[part].extend((o, b ^ complement) for o, b in endpoints)
    assert all(len(pair) == 2 for pair in terminals.values())
    strand_ids = sorted(terminals)
    roots = {part: min(e for e, (c, _) in evens.items() if c == part) for part in strand_ids}

    for differences in product((1, 2, 3), repeat=len(strand_ids)):
        d = dict(zip(strand_ids, differences))
        odds = components([e for e, x in enumerate(X) if x & 1],
                          [(a, b, 0 if e is None else d[evens[e][0]]) for a, b, e in odd_links])
        if odds is None:
            continue
        domains = [range(4) for _ in {p for p, _ in odds.values()}]
        descriptions = {}
        equalities = []
        even_masks = {}
        for part in sorted({p for p, _ in evens.values()}):
            if part not in terminals:
                even_masks[part] = (len(domains), tuple(PAIRS))
                domains.append(range(6))
                continue
            endpoint_tables = []
            for odd_edge, complement in terminals[part]:
                c, offset = odds[odd_edge]
                masks = tuple(((1 << (t ^ offset)) | (1 << (t ^ offset ^ d[part])))
                              ^ (15 if complement else 0) for t in range(4))
                endpoint_tables.append((c, masks))
            even_masks[part] = endpoint_tables[0]
            equalities.append(endpoint_tables)
        for e, x in enumerate(X):
            if x in (0, 4):
                descriptions[e] = (None, (0 if x == 0 else 15,))
            elif x & 1:
                c, off = odds[e]
                descriptions[e] = (c, tuple((1 << (t ^ off)) ^ (15 if x == 3 else 0)
                                             for t in range(4)))
            else:
                part, swap = evens[e]
                c, bank = even_masks[part]
                descriptions[e] = (c, tuple(m ^ (15 if swap else 0) for m in bank))
        key = tuple((roots[part], d[part]) for part in strand_ids)
        yield key, domains, equalities, descriptions


class Relations:
    def __init__(self, domains):
        self.domain = {v: set(vals) for v, vals in enumerate(domains)}
        self.table = {}

    def intersect(self, a, b, pairs):
        if a == b:
            self.domain[a] &= {x for x, y in pairs if x == y}
            return
        if a > b:
            a, b = b, a
            pairs = {(y, x) for x, y in pairs}
        key = (a, b)
        if key in self.table:
            self.table[key] &= pairs
        else:
            self.table[key] = set(pairs)

    def copy(self):
        out = Relations([])
        out.domain = {v: set(s) for v, s in self.domain.items()}
        out.table = {e: set(s) for e, s in self.table.items()}
        return out

    def reduce(self):
        while True:
            if any(not s for s in self.domain.values()) or any(not r for r in self.table.values()):
                return False
            neighbors = {v: [] for v in self.domain}
            for a, b in self.table:
                neighbors[a].append(b)
                neighbors[b].append(a)
            v = next((v for v, adj in neighbors.items() if len(adj) <= 2), None)
            if v is None:
                return True
            candidates = self.domain.pop(v)
            banks = []
            for u in neighbors[v]:
                a, b = sorted((v, u))
                rel = self.table.pop((a, b))
                banks.append({(x if v == a else y, y if v == a else x) for x, y in rel})
            if len(banks) == 1:
                self.domain[neighbors[v][0]] &= {y for x, y in banks[0] if x in candidates}
            elif len(banks) == 2:
                # Compose the two relations at an allowed value of the eliminated variable.
                pairs = {(a, b) for x, a in banks[0] for y, b in banks[1] if x == y and x in candidates}
                self.intersect(*neighbors[v], pairs)

    def chord_ends(self):
        leader = {v: v for v in self.domain}

        def find(v):
            while leader[v] != v:
                v = leader[v]
            return v

        selected = []
        for a, b in self.table:
            u, v = find(a), find(b)
            if u == v:
                selected.append(a)
            else:
                leader[u] = v
        return selected

    def feasible(self, stats):
        original_rank = len(self.chord_ends())
        if not self.reduce():
            return False
        assert len(self.domain) <= 2*original_rank
        if not self.domain:
            return True
        stats['nonempty reduced cores'] += 1
        stats['largest core order'] = max(stats['largest core order'], len(self.domain))
        stats['largest original cycle rank'] = max(stats['largest original cycle rank'], original_rank)
        feedback = sorted(set(self.chord_ends()))
        assert len(feedback) <= original_rank
        for assign in product(*(self.domain[v] for v in feedback)):
            trial = self.copy()
            for v, x in zip(feedback, assign):
                if x not in trial.domain.pop(v):
                    break
                for edge in [e for e in trial.table if v in e]:
                    a, b = edge
                    rel = trial.table.pop(edge)
                    if a == v:
                        trial.domain[b] &= {z for y, z in rel if y == x}
                    else:
                        trial.domain[a] &= {y for y, z in rel if z == x}
            else:
                if trial.reduce():
                    assert not trial.domain
                    return True
        return False


def projection(model, lower, rings, coefficient, stats):
    _, domains, equalities, descriptions = model
    n = len(domains)
    rel = Relations(domains + [range(5) for _ in range(2)])
    for (a, left), (b, right) in equalities:
        rel.intersect(a, b, {(i, j) for i, x in enumerate(left)
                             for j, y in enumerate(right) if x == y})
    base = sum(coefficient)
    mask_weight = [2*sum(x for j, x in enumerate(coefficient) if m >> j & 1) for m in range(16)]
    for e, (v, masks) in descriptions.items():
        values = [(base*lower[e] + mask_weight[m]) % 5 for m in masks]
        if e in rings:
            shift = n+rings[e]
            if v is None:
                rel.domain[shift].discard(-values[0] % 5)
            else:
                rel.intersect(v, shift, {(i, s) for i, x in enumerate(values)
                                          for s in range(5) if (x+s) % 5})
        elif v is None:
            if not values[0]:
                return False
        else:
            rel.domain[v] &= {i for i, x in enumerate(values) if x}
    return rel.feasible(stats)


def fixture(name, order, marked, centers, g):
    k = len(order)
    factor = [(i, (i+1) % k) for i in range(k)]
    factor += [(k+i, k+order[(j+1) % k]) for j, i in enumerate(order)]
    # Reverse negative marks in the binary model. They impose only a nonzero test,
    # so the physical coefficient check can keep all spokes in their original direction.
    spokes = [(k+i, i) if i in marked and g[2*k+i] < 0 else (i, k+i) for i in range(k)]
    lower = [c-1 for c in centers] + [0 if i in marked else -1 for i in range(k)]
    X = [7-2*c+g[e] for e, c in enumerate(centers)]
    X += [1 if i in marked else 2+g[2*k+i] for i in range(k)]
    ring_id = {i: i//k for i in range(2*k)}
    cases = list(models(factor + spokes, X))
    stats = Counter()
    stats['models with a six-state circuit'] = sum(any(len(v) == 6 for v in m[1]) for m in cases)
    predictions = {(m[0], a) for m in cases for a in COEFFICIENTS
                   if projection(m, lower, ring_id, a, stats)}

    # Independent integer conservation along both original circuits. Test both constants explicitly.
    target = tuple((10 if e < 2*k else 0) + 2*z for e, z in enumerate(g))
    pool = []
    options = [(0, 2*g[2*k+i]) if i in marked else (-1, 1) for i in range(k)]
    for j in product(*options):
        top = ring_currents(j, (1, 2, 3, 4))
        bottom = ring_currents([-j[i] for i in order], (1, 2, 3, 4))
        for upper, low in product(top, bottom):
            row = upper + low + j
            if all(row[e] in (c-1, c+1) for e, c in enumerate(centers)):
                pool.append(row)
    direct = set()
    labels = [e for e, _ in cases[0][0]]
    rows = set()
    for ids in compatible_tuples(pool, target):
        rows.update(permutations(ids))
    for ids in rows:
        sheets = [pool[i] for i in ids]
        columns = list(zip(*sheets))
        key = []
        for e in labels:
            assert X[e] == 2 and not (e >= 2*k and e-2*k in marked)
            a, b = [i for i, x in enumerate(columns[e]) if x == lower[e]+2]
            key.append((e, a ^ b))
        key = tuple(key)
        for a in COEFFICIENTS:
            raw = [sum(b*c for b, c in zip(a, col)) % 5 for col in columns]
            if not all(raw[2*k:]):
                continue
            if any(all((raw[e]+s) % 5 for e in range(k))
                   and all((raw[e]+t) % 5 for e in range(k, 2*k))
                   for s, t in product(range(5), repeat=2)):
                direct.add((key, a))
    assert predictions == direct, (name, list(predictions ^ direct)[:2])
    total = len(cases)*len(COEFFICIENTS)
    print(f'{name}: {len(rows)} physical tuples, {len(cases)} closed d, '
          f'{len(direct)}/{total} successful (d,coefficient) tests; {dict(stats)}')
    return total, len(direct), stats


def main():
    assert len(COEFFICIENTS) == 156
    prism_order = (0, 1, 2, 3)
    petersen_order = (0, 2, 4, 1, 3)
    instances = [
        ('coupled square prism', prism_order, set(), (2, 3)*4,
         (0, 0, -1, -1, 0, 0, 1, 1, -1, 0, 1, 0)),
        ('balanced-circle square prism', prism_order, set(), (2, 3)*4,
         (1,)*8 + (0,)*4),
        ('hexagonal prism with a surviving core', tuple(range(6)), set(),
         (2, 3)*3 + (3, 2)*3, (0, 1)*3 + (0, -1)*3 + (1, -1)*3),
        ('marked Petersen', petersen_order, {0, 1, 2},
         (2, 2, 2, 3, 2, 2, 2, 3, 3, 2),
         (0, 1, 0, 0, -1, -1, 0, 1, 0, 0, -1, -1, 1, 0, 1)),
    ]
    results = [fixture(*instance) for instance in instances]
    assert [(n, ok) for n, ok, _ in results] == [
        (1404, 528), (156, 155), (7956, 7068), (3276, 1734)]
    assert results[1][2]['models with a six-state circuit'] == 1
    assert results[2][2]['nonempty reduced cores'] == 7068
    # A negative test that stays nonempty after all low-degree projections.
    for colors in (3, 4):
        domains = [range(colors)] * 4
        test = Relations(domains)
        for a in range(4):
            for b in range(a):
                test.intersect(a, b, {(i, j) for i in domains[a] for j in domains[b] if i != j})
        assert test.feasible(Counter()) == (colors == 4)
    print(sum(n for n, _, _ in results), 'physical comparison tests')


if __name__ == '__main__':
    main()
