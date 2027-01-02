"""Compare nonlinear triple superpositions with all full ternary flows on physical fixtures."""

from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, product

from verify_paired_puncture_flows import flows


FRAME = ((1, 1, 1), (1, 2, 2), (2, 1, 2), (2, 2, 1))
ORDINARY = {tuple(t * x % 3 for x in w): (i, t) for i, w in enumerate(FRAME) for t in (1, 2)}
MARKED = {tuple((x - y) % 3 for x, y in zip(FRAME[a], FRAME[b])): (a, b)
          for a in range(4) for b in range(4) if a != b}


def divergence(n, edges, row):
    d = [0] * n
    for (u, v), x in zip(edges, row):
        d[u] += x
        d[v] -= x
    return tuple(x % 3 for x in d)


@lru_cache(maxsize=None)
def forest_order(n, edges, mark):
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if mark & (1 << i):
            adj[u].append((v, i))
            adj[v].append((u, i))
    seen, post, roots = set(), [], []
    for root in range(n):
        if root in seen:
            continue
        roots.append(root)
        seen.add(root)
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v, i in adj[u]:
                if v not in seen:
                    seen.add(v)
                    post.append((v, u, i))
                    queue.append(v)
    if len(post) != mark.bit_count():
        return None
    return roots, tuple(reversed(post))


def forest_correction(n, edges, row, order):
    delta = list(divergence(n, edges, row))
    y = [0] * len(edges)
    roots, postorder = order
    for v, u, i in postorder:
        y[i] = (delta[v] if v == edges[i][1] else -delta[v]) % 3
        delta[u] += delta[v]
    if any(delta[r] % 3 for r in roots):
        return None
    assert divergence(n, edges, y) == tuple(-x % 3 for x in divergence(n, edges, row))
    return y


def check_layer_choices(n, edges, layers, alpha, marked):
    # Independently vary every nonzero current while preserving each boundary.
    responses = []
    for layer in layers:
        indices = [i for i, x in enumerate(layer) if x]
        choices = set()
        for xs in product((1, 2), repeat=len(indices)):
            trial = [0] * len(edges)
            for i, x in zip(indices, xs):
                trial[i] = x
            if divergence(n, edges, trial) == alpha:
                choices.add(tuple(trial[i] for i in marked))
        responses.append(choices)
    raw_success = False
    for assignment in product(*responses):
        for positive in combinations(range(4), 2):
            if all(sum((1 if j in positive else -1) * row[i]
                       for j, row in enumerate(assignment)) % 3 for i in range(3)):
                raw_success = True
                break
    changes = [{sum(1 << k for k, i in enumerate(marked) if vals[k] != layer[i])
                for vals in allowed} for layer, allowed in zip(layers, responses)]
    degrees = [sum(bool(layer[i]) for i in marked) for layer in layers]
    if 3 in degrees:
        center = degrees.index(3)
        criterion = any(len(changes[i]) > 1 for i in range(4) if i != center)
        criterion |= any(s.bit_count() == 1 for s in changes[center])
    else:
        assert sorted(degrees) == [0, 2, 2, 2]
        criterion = any(s.bit_count() == 1 for row in changes for s in row)
    assert raw_success == criterion


def checked_outputs(n, edges, fs, mark, order, complete, test_layers=False):
    columns = list(zip(*fs))
    normal, marked = {}, {}
    layers = [[0] * len(edges) for _ in FRAME]
    for i, column in enumerate(columns):
        if mark & (1 << i):
            a, b = marked[i] = MARKED[column]
            layers[a][i], layers[b][i] = 1, 2
        else:
            a, val = normal[i] = ORDINARY[column]
            layers[a][i] = val
    pointwise = tuple(x*y*z % 3 for x, y, z in columns)
    alpha = divergence(n, edges, pointwise)
    assert all(divergence(n, edges, layer) == alpha for layer in layers)
    if test_layers:
        check_layer_choices(n, edges, layers, alpha, marked)
    for v in range(n):
        sites = [(i, 1 if v == u else -1) for i, (u, w) in enumerate(edges) if v in (u, w)]
        if len(sites) == 5 and all(i in normal for i, _ in sites):
            minority = []
            for f in fs:
                inc = [(i, s*f[i] % 3) for i, s in sites]
                signs = Counter(x for _, x in inc)
                minority.append(next(i for i, x in inc if signs[x] == 1))
            assert bool(alpha[v]) == (len(set(minority)) == 3)
    y = forest_correction(n, edges, pointwise, order)
    actual = set()
    if y is not None:
        for minus in (None, 0, 1, 2, 3):
            if minus is None:
                feasible = all(y[i] for i in marked)
            else:
                feasible = all((minus in (a, b) if y[i] == 0
                                else minus != (a if y[i] == 1 else b))
                               for i, (a, b) in marked.items())
            s = tuple(2 if a == minus else 1 for a in range(4))
            row = tuple((sum(s[j]*layers[j][i] for j in range(4)) + sum(s)*y[i]) % 3
                        for i in range(len(edges)))
            assert not any(divergence(n, edges, row))
            assert all(row) == feasible
            if feasible:
                actual.add(row)
                actual.add(tuple(-x % 3 for x in row))
    # Independent direction. Test every full physical flow for being constant,
    # up to the reference sign, on each ordinary projective signature.
    expected = set()
    for row in complete:
        values = {}
        for i, (a, t) in normal.items():
            out = row[i]*t % 3
            if values.setdefault(a, out) != out:
                break
        else:
            expected.add(row)
    assert actual == expected
    return actual, y is not None


def check_graph(n, edges, per_hole, multizero=False):
    full = (1 << len(edges)) - 1
    inventory = defaultdict(list)
    for x, mask in flows(n, edges):
        inventory[full ^ mask].append(x)
    complete = inventory[0]

    @lru_cache(maxsize=None)
    def has_pair_repair(f, g, e, h):
        # Exhaust all actual flows of the two supported graphs, not only block reversals.
        supports = []
        for sign in (1, -1):
            zero = sum(1 << j for j, (a, b) in enumerate(zip(f, g)) if (a+sign*b) % 3 == 0)
            supports.append({x[e]*x[h] % 3 for x in inventory.get(zero, ())})
        return bool(supports[0] & supports[1])

    holes = [h for h in inventory if 1 <= h.bit_count() <= (2 if multizero else 1)]
    stats = Counter()
    example = None
    for a, b, c in combinations(holes, 3):
        if (a & b) or (b & c) or (a & c):
            continue
        marked = a | b | c
        order = forest_order(n, edges, marked)
        if order is None:
            continue
        choices = [tuple(x for x in inventory[h] if next(v for v in x if v) == 1)[:per_hole]
                   for h in (a, b, c)]
        for fs in product(*choices):
            test_layers = marked.bit_count() == 3 and stats['layer_tests'] < 24
            actual, corrected = checked_outputs(n, edges, fs, marked, order, complete, test_layers)
            stats['layer_tests'] += test_layers
            stats['triples'] += 1
            stats['forest_extensions'] += corrected
            stats['full_repairs'] += bool(actual)
            if max(a.bit_count(), b.bit_count(), c.bit_count()) > 1:
                stats['multiple_zeros'] += 1
            elif actual:
                marks = tuple(h.bit_length()-1 for h in (a, b, c))
                if not any(has_pair_repair(fs[i], fs[j], marks[i], marks[j])
                           for i, j in combinations(range(3), 2)):
                    stats['all_pairs_fail'] += 1
                    if example is None:
                        example = marks, fs, min(actual)
    return stats, example


def check_three_way_witness():
    edges = tuple(combinations(range(6), 2))
    fs = tuple(tuple(map(int, word)) for word in
               ("111120112112121", "121111102111211", "121111120111122"))
    marks = (5, 7, 8)
    table = defaultdict(list)
    for f, mask in flows(6, edges):
        table[mask].append(f)
    full = (1 << len(edges)) - 1
    for f, m in zip(fs, marks):
        assert f in table[full ^ (1 << m)]
    profiles = []
    for i, j in combinations(range(3), 2):
        for sign in (1, -1):
            support = sum(1 << e for e, (x, y) in enumerate(zip(fs[i], fs[j]))
                          if (x + sign*y) % 3)
            fam = table[support]
            profiles.append((len(fam), {f[marks[i]]*f[marks[j]] % 3 for f in fam}))
    assert profiles == [(2, {1}), (2, {2}), (2, {2}), (2, {1}), (4, {1}), (2, {2})]
    mask = sum(1 << m for m in marks)
    actual, corrected = checked_outputs(6, edges, fs, mask, forest_order(6, edges, mask), table[full])
    assert corrected and tuple(map(int, "121111111111121")) in actual


def check_four_walsh_inputs():
    n = 6
    edges = tuple(combinations(range(n), 2))
    all_rows = flows(n, edges)
    full = (1 << len(edges)) - 1
    marks = (1, 5, 9, 10)  # The star edges 02, 12, 23 and 24.
    mark = sum(1 << i for i in marks)
    order = forest_order(n, edges, mark)
    inputs = [tuple(map(int, word)) for word in
              ("101221111112122", "111120112112121", "111121111011111", "111211111101121")]
    for i, f in zip(marks, inputs):
        assert (f, full ^ (1 << i)) in all_rows
    complete = [f for f, support in all_rows if support == full]
    for ix in combinations(range(4), 3):
        submask = sum(1 << marks[i] for i in ix)
        result, _ = checked_outputs(n, edges, [inputs[i] for i in ix], submask,
                                    forest_order(n, edges, submask), complete)
        assert not result
    coordinates = list(zip(*inputs))
    monomials = inputs + [tuple((col[i]*col[j]*col[k]) % 3 for col in coordinates)
                          for i, j, k in combinations(range(4), 3)]
    # The only independent component test is at isolated vertex 5.
    constraints = [divergence(n, edges, f)[5] for f in monomials]
    assert constraints[:4] == [0] * 4
    predicted = set()
    for c in product(range(3), repeat=8):
        if sum(a*b for a, b in zip(c, constraints)) % 3:
            continue
        row = tuple(sum(a*b for a, b in zip(c, v)) % 3 for v in zip(*monomials))
        if not all(x for i, x in enumerate(row) if i not in marks):
            continue
        correction = forest_correction(n, edges, row, order)
        assert correction is not None
        result = tuple((a+b) % 3 for a, b in zip(row, correction))
        if all(result):
            predicted.add(result)
    expected = set()
    for f, support in all_rows:
        if support != full:
            continue
        seen = {}
        for i in range(len(edges)):
            if i in marks:
                continue
            scale = coordinates[i][0]
            sig = tuple(x*scale % 3 for x in coordinates[i])
            val = f[i]*scale % 3
            if seen.setdefault(sig, val) != val:
                break
        else:
            expected.add(f)
    assert len(predicted) == 4 and predicted == expected
    print(f"Four witnesses: all 6,561 Walsh coefficient vectors yield {len(predicted)} full flows.")


if __name__ == "__main__":
    fixtures = [(4, tuple(combinations(range(4), 2)), 2, False),
                (5, tuple(combinations(range(5), 2)), 2, True),
                (6, tuple(combinations(range(6), 2)), 1, False)]
    total = Counter()
    for n, edges, limit, multi in fixtures:
        results, witness = check_graph(n, edges, limit, multi)
        total.update(results)
        print(f"K{n}: {dict(results)}")
        if witness is not None:
            marks, fs, result = witness
            print("  First triple with all pair repairs blocked:", marks,
                  ["".join(map(str, f)) for f in fs], "".join(map(str, result)))
    assert total['multiple_zeros'] and total['full_repairs']
    assert total['triples'] == 6131 and total['multiple_zeros'] == 4800
    check_three_way_witness()
    check_four_walsh_inputs()
