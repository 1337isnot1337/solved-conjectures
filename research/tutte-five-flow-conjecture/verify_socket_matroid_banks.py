"""Check the bipartite socket response and maximum-cut prescriptions."""

from itertools import combinations, product
from math import comb

from verify_private_bisection_entropy import flows


def socket_words(n, edges, signs, sockets, layers):
    incident = [[] for _ in range(n)]
    for i, v in enumerate(sockets):
        incident[v].append(i)
    words = set()
    for values in product(range(layers + 1), repeat=len(edges)):
        remaining = [layers] * n
        for (v, w), z in zip(edges, values):
            remaining[v] -= z
            remaining[w] -= z
        if min(remaining) < 0:
            continue
        options = [[row for row in product(range(layers + 1), repeat=len(ports))
                    if sum(row) == remaining[v]] for v, ports in enumerate(incident)]
        for rows in product(*options):
            word = [0] * len(sockets)
            for v, ports in enumerate(incident):
                for i, z in zip(ports, rows[v]):
                    word[i] = z if signs[v] == 1 else layers - z
            words.add(tuple(word))
    return words


def check_fragment(signs, edges):
    n = len(signs)
    sockets = [v for v in range(n) for _ in range(3 - sum(v in e for e in edges))]
    one = socket_words(n, edges, signs, sockets, 1)
    two = socket_words(n, edges, signs, sockets, 2)
    assert two == {tuple(x + y for x, y in zip(a, b)) for a in one for b in one}
    t_u = sum(signs[v] == 1 for v in sockets)
    t_w = len(sockets) - t_u
    rank, remainder = divmod(t_u + 2 * t_w, 3)
    assert remainder == 0 and {sum(row) for row in one} == {rank}
    uniform = True
    cut_bounds = []
    for mask in range(1 << n):
        indices = [i for i, v in enumerate(sockets) if mask >> v & 1]
        a = sum(signs[sockets[i]] == 1 for i in indices)
        b = len(indices) - a
        cut_ends = [v if mask >> v & 1 else w for v, w in edges
                    if (mask >> v ^ mask >> w) & 1]
        p = sum(signs[v] == 1 for v in cut_ends)
        q = len(cut_ends) - p
        uniform &= p + 2 * q >= min(2 * a + b, t_u - a + 2 * (t_w - b))
        cut_bounds.append((indices, (a + 2 * b + p + 2 * q) // 3))
    assert uniform == (len(one) == comb(len(sockets), rank))
    for word in product(range(3), repeat=len(sockets)):
        predicted = sum(word) == 2 * rank and all(
            sum(word[i] for i in indices) <= 2 * bound for indices, bound in cut_bounds)
        assert predicted == (word in two)
    print(f"{len(sockets)} sockets, {len(one)} bases, {len(two)} two-layer words, "
          f"uniform={uniform}")


def check_core(n, edges, want_unbalanced):
    masks = range(1 << n)
    widths = [sum((mask >> v ^ mask >> w) & 1 for v, w in edges) for mask in masks]
    for mask in masks:
        if widths[mask] != max(widths):
            continue
        signs = [1 if mask >> v & 1 else -1 for v in range(n)]
        defects = [(v, w) for v, w in edges if signs[v] == signs[w]]
        excess = sum(signs[v] for v, _ in defects)
        if excess >= 0 and bool(excess) == want_unbalanced:
            break
    else:
        raise AssertionError("Missing maximum-cut fixture")
    core = {v for pair in defects for v in pair}
    socket_edges = [(i, v if v in core else w, w if v in core else v)
                    for i, (v, w) in enumerate(edges) if (v in core) != (w in core)]
    ports = {v: [i for i, (_, owner, _) in enumerate(socket_edges) if owner == v]
             for v in core}
    exterior = sorted(set(range(n)) - core)
    internal = [(exterior.index(v), exterior.index(w)) for v, w in edges
                if v not in core and w not in core]
    exterior_signs = [signs[v] for v in exterior]
    socket_ends = [exterior.index(v) for _, _, v in socket_edges]
    surface = socket_words(len(exterior), internal, exterior_signs, socket_ends, 2)
    physical = set()
    odd = (0, 1, -3, 3, -1)
    for flow in flows(n, edges):
        outward = [0] * n
        for (v, w), value in zip(edges, flow):
            outward[v] += odd[value]
            outward[w] -= odd[value]
        if any(outward[v] != 5 * signs[v] for v in exterior):
            continue
        observed = []
        for i, _, v in socket_edges:
            current = odd[flow[i]] * (1 if edges[i][0] == v else -1)
            z = (3 - signs[v] * current) // 2
            observed.append(z if signs[v] == 1 else 2 - z)
        physical.add((tuple(outward[v] // 5 for v in range(n)), tuple(observed)))

    r = excess // 3
    choices = [(i, v) for i, pair in enumerate(defects) for v in pair
               if signs[v] == 1 and len(ports[v]) == 2]
    tested = feasible = 0
    for selection in combinations(choices, r):
        flipped = dict(selection)
        if len(flipped) != r:
            continue
        local = []
        corrected = signs.copy()
        for i, (v, w) in enumerate(defects):
            if i not in flipped:
                local.append([{p: 1} for p in ports[v] + ports[w]])
                continue
            center = flipped[i]
            mate = w if v == center else v
            corrected[center] *= -1
            options = []
            for loads in product(range(3), repeat=len(ports[mate])):
                if sum(loads) == 2:
                    options.append({**dict.fromkeys(ports[center], 2),
                                    **dict(zip(ports[mate], loads))})
            local.append(options)
        assert sum(corrected) == 0
        for rows in product(*local):
            z = [0] * len(socket_edges)
            for row in rows:
                for i, value in row.items():
                    z[i] = value
            word = tuple(value if signs[v] == 1 else 2 - value
                         for value, (_, _, v) in zip(z, socket_edges))
            extends = word in surface
            assert extends == ((tuple(corrected), word) in physical)
            feasible += extends
            tested += 1
    assert tested and feasible
    print(f"{len(defects)} defects, {r} flips, {feasible}/{tested} core words extend")


if __name__ == "__main__":
    check_fragment([1, -1, 1, -1], [(0, 1), (1, 2), (2, 3), (3, 0)])
    check_fragment([1, -1, 1], [(0, 1), (1, 2)])
    prism = [(i + 5 * b, (i + 1) % 5 + 5 * b) for b in range(2) for i in range(5)]
    prism += [(i, i + 5) for i in range(5)]
    check_core(10, prism, False)
    labels = list(combinations(range(5), 2))
    petersen = [(i, j) for i, a in enumerate(labels) for j, b in enumerate(labels[:i])
                if set(a).isdisjoint(b)]
    check_core(10, petersen, True)
