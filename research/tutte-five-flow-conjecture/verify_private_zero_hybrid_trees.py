"""Replay the private-edge hybrid repairs using only the Python standard library."""

from itertools import product


UNITS = (1, 2, 3, 4)


def gate(currents):
    """Return 0 for ordinary, 1 for reciprocal, or None if neither applies."""
    for repeated in UNITS:
        for defect, factor in ((0, -2), (1, 2)):
            if sorted(currents) == sorted((repeated, repeated, factor * repeated % 5)):
                return defect
    return None


def root_costs(current, roles):
    costs = {}
    for switch in product((False, True), repeat=2):
        arms = [
            (f * (1 if not change else (-1 if marked else -2))) % 5
            for f, change, marked in zip((current, -current), switch, roles)
        ]
        for e in UNITS:
            status = gate([e] + arms)
            if status is not None:
                costs[e] = min(costs.get(e, 8), sum(switch) + status)
    return costs


def check_roots():
    cases = list(product(UNITS, product((False, True), repeat=2)))
    for (x, roles_u), (y, roles_v) in product(cases, repeat=2):
        uc, vc = root_costs(x, roles_u), root_costs(y, roles_v)
        costs = [cost + vc[-e % 5] for e, cost in uc.items() if -e % 5 in vc]
        hard = all(roles_u) and all(roles_v) and y not in (x, -x % 5)
        assert (not costs) == hard
        assert not costs or min(costs) <= 3
    print(f"{len(cases)**2} pairs of local root configurations")


def check_port_support():
    from fractions import Fraction
    from itertools import combinations

    def rank(rows):
        basis = {}
        for row in rows:
            row = list(map(Fraction, row))
            for column in range(len(row)):
                coefficient = row[column]
                if not coefficient:
                    continue
                if column not in basis:
                    basis[column] = [v / coefficient for v in row]
                    break
                row = [v - coefficient * w for v, w in zip(row, basis[column])]
        return len(basis)

    for arity, special in ((4, ((0, 1),)), (5, ((0, 1), (3, 4)))):
        # At four ports a pair fixes the opposite pair on the other two ports.
        pairs = list(combinations(range(arity), 2))
        if arity == 4:
            pairs = [pair for pair in pairs if pair[0] == 0]
        rows = []
        for word in product(UNITS, repeat=arity):
            if sum(word) % 5 or any((word[i] + word[j]) % 5 == 0 for i, j in special):
                continue
            rows.append([1] + [int((word[i] + word[j]) % 5 == 0) for i, j in pairs])
        actual = rank(rows)
        assert actual == 1 + len(pairs) - len(special)
        print(f"{arity}-port forbidden-word rank {actual}, with {len(special)} surviving coefficients")

    # Check each admissible pair of unchanged signed incidences at the two ends.
    tested = 0
    for x in UNITS:
        arm_s, arm_t = -x % 5, x
        for s_pair, t_pair in product(product(UNITS, repeat=2), repeat=2):
            if (gate((arm_s, *s_pair)) != 0 or arm_s not in s_pair or
                    gate((arm_t, *t_pair)) != 0 or arm_t not in t_pair):
                continue
            assert gate((2*x % 5, *s_pair)) == gate((-2*x % 5, *t_pair)) == 1
            assert gate((-2*x % 5, -2*x % 5, -x % 5)) == 0
            assert gate((2*x % 5, 2*x % 5, x)) == 0
            tested += 1
    assert tested == 16
    print(f"{tested} sign-and-slot repairs on the prescribed three-edge path")

    # The independently proved path face is constant on the two ordinary
    # triples. Each triple determines one candidate for the middle wire.
    ordinary = [w for w in product(UNITS, repeat=3) if gate(w) == 0]
    def request(w):
        old_at_root = -w[0]
        return (2 if w[0] not in w[1:] else -2) * old_at_root % 5

    pairs = [(a, b) for a, b in product(ordinary, repeat=2)
             if (request(a) + request(b)) % 5 == 0]
    assert len(ordinary)**2 == 144 and len(pairs) == 36
    assert sum(a[0] in a[1:] and b[0] in b[1:] for a, b in pairs) == 16
    assert sum(a[0] not in a[1:] and b[0] not in b[1:] for a, b in pairs) == 4
    print("36 of 144 private pairs agree, with both arms repeated in 16 and exceptional in 4")

    # For fixed magnitudes the repeated incidences must change signs together.
    # A different sign on the exceptional incidence then toggles the gate.
    for initial in product(UNITS, repeat=3):
        old_gate = gate(initial)
        if old_gate is None:
            continue
        repeated = [j for j in range(3) if initial.count(initial[j]) == 2]
        left, right = repeated
        exceptional = 3 - left - right
        for signs in product((1, -1), repeat=3):
            changed = tuple(x * sign % 5 for x, sign in zip(initial, signs))
            expected = None
            if signs[left] == signs[right]:
                expected = old_gate ^ (signs[left] != signs[exceptional])
            assert gate(changed) == expected
    print("All 192 local hybrid sign changes satisfy the fixed-magnitude rule")


def check_path(depth, f, y):
    # Every tip without a continuing vertex is a physical half-edge.
    stars = {}
    values = []

    def edge(u, v, value):
        index = len(values)
        values.append(value % 5)
        stars.setdefault(u, []).append((index, 1))
        if v is not None:
            stars.setdefault(v, []).append((index, -1))
        return index

    missing = edge("u", "v", 0)
    edge("u", None, -f)
    old_path = f
    path = []
    siblings = {}
    for i in range(1, depth + 1):
        before = "u" if i == 1 else ("p", i - 1)
        here = ("p", i)
        path.append(edge(before, here, old_path))
        if i == depth:
            edge(here, None, -old_path)
            edge(here, None, 2 * old_path)
        else:
            k = 3 * old_path % 5
            sibling = ("s", i)
            siblings[i] = edge(here, sibling, k)
            edge(sibling, None, 3 * k)
            edge(sibling, None, 3 * k)
            old_path = k
    v_arms = []
    for j, arm in enumerate((y, -y)):
        v_arms.append(edge("v", ("v", j), arm))
        edge(("v", j), None, 3 * arm)
        edge(("v", j), None, 3 * arm)

    def outward(site):
        return [sign * values[i] % 5 for i, sign in stars[site]]

    initial = values[:]
    assert all(sum(outward(site)) % 5 == 0 for site in stars)
    assert all(gate(outward(site)) == 0 for site in stars if site not in ("u", "v"))
    values[path[-1]] = -2 * initial[path[-1]] % 5
    values[path[-2]] = 2 * initial[path[-2]] % 5
    i = depth - 2
    while i >= 2:
        values[siblings[i]] = -initial[siblings[i]] % 5
        values[path[i-1]] = -2 * initial[path[i-1]] % 5
        values[path[i-2]] = 2 * initial[path[i-2]] % 5
        i -= 2
    if i:
        values[path[0]] = 2 * initial[path[0]] % 5
    values[missing] = -f % 5
    for arm in v_arms:
        values[arm] = -initial[arm] % 5
        if gate(outward("v")) == 0:
            break
        values[arm] = initial[arm]
    else:
        raise AssertionError("no ordinary completion at the opposite endpoint")
    statuses = [gate(outward(site)) for site in stars]
    assert 0 not in values and None not in statuses
    assert sum(statuses) == 1 + (depth + 1) // 2


def check_trees():
    tested = 0
    for depth, f, sign in product(range(2, 31), UNITS, (1, -1)):
        check_path(depth, f, 2 * sign * f % 5)
        tested += 1
    print(f"{tested} physical tree repairs, escape depths two through thirty")


def check_rims():
    options = {}
    for a, b in product(UNITS, repeat=2):
        valid = {c for c in UNITS if gate([a, -b % 5, c]) is not None}
        predicted = set()
        if b != a:
            banned = a if b == -a % 5 else b
            predicted = set(UNITS) - {-a % 5, banned}
        assert valid == predicted
        options[a, b] = valid

    def closes(spokes):
        for start in UNITS:
            states = {start}
            for a in spokes:
                states = {c for b in states for c in options[a, b]}
            if start in states:
                return True
        return False

    counts = {}
    for m in range(3, 10):
        # Fix the private-zero position and normalize the next edge to one.
        total = passes = 0

        def extend(rim):
            nonlocal total, passes
            if len(rim) < m:
                for b in UNITS:
                    if b != rim[-1]:
                        extend(rim + [b])
                return
            spokes = [(rim[i - 1] - rim[i]) % 5 for i in range(m)]
            assert 0 not in spokes
            total += 1
            passes += closes(spokes)

        extend([0, 1])
        if m >= 6:
            assert passes == total
        counts[m] = (passes, total)
    assert counts[5][0] < counts[5][1]
    print("private-rim rows admitting hybrid completion", counts)


def index_supports(n, edges):
    """Enumerate disjoint odd and index-two edge sets without choosing phases."""
    for labels in product((0, 1, 2), repeat=len(edges)):
        odd = [[] for _ in range(n)]
        even_deg = [0] * n
        for label, (u, v), e in zip(labels, edges, range(len(edges))):
            if label == 1:
                odd[u].append((e, v))
                odd[v].append((e, u))
            if label == 2:
                even_deg[u] += 1
                even_deg[v] += 1
        if any(len(odd[v]) not in (0, 2) or
               (not odd[v] and even_deg[v] not in (0, 2)) for v in range(n)):
            continue
        zero_sites = sum(not odd[v] and even_deg[v] == 0 for v in range(n))
        visited = set()
        circuits = []
        for v in range(n):
            if not odd[v] or v in visited:
                continue
            marks = []
            site, prev = v, None
            while site not in visited:
                visited.add(site)
                if even_deg[site]:
                    marks.append(site)
                prev, site = next((e, w) for e, w in odd[site] if e != prev)
            circuits.append(marks)
        if all(len(marks) % 2 == 0 for marks in circuits):
            yield (-3)**zero_sites, circuits


def check_polarized():
    from math import comb
    from verify_klein_zero_star_transform import hybrid_counts

    graphs = [
        (4, [(u, v) for u in range(4) for v in range(u + 1, 4)]),
        (6, list(product(range(3), range(3, 6)))),
    ]
    total = 0
    for n, edges in graphs:
        true_counts = hybrid_counts(n, edges)
        supports = list(index_supports(n, edges))
        for mask in range(1 << n):
            width = sum(((mask >> u) ^ (mask >> v)) & 1 for u, v in edges)
            gaussian = at_five = truncated = 0
            for weight, circuits in supports:
                constant = endpoint = weight
                h = sum(map(len, circuits))
                for marks in circuits:
                    r = sum((index ^ (mask >> v)) & 1 for index, v in enumerate(marks))
                    m = len(marks)
                    exponent = abs(2*r - m)
                    # Twice the real part of (-1+2i)^exponent, exponent even.
                    trace = 2 * sum(comb(exponent, j) * (-4)**(j//2)
                                    for j in range(0, exponent + 1, 2))
                    endpoint *= 5**min(r, m-r) * trace
                    if not marks:
                        constant *= 2
                    elif r in (0, m):
                        constant *= 2**m
                    else:
                        constant = 0
                assert not constant or h <= width
                gaussian += constant
                at_five += endpoint
                if h <= width + 2:
                    truncated += endpoint
            assert at_five == 2**n * true_counts[mask]
            assert (gaussian - at_five) % 5 == 0
            assert (truncated - at_five) % 25 == 0
            total += 1
    print(f"{total} polarized cut sums, exact endpoint and reductions modulo 5 and 25")


if __name__ == "__main__":
    check_roots()
    check_port_support()
    check_trees()
    check_rims()
    check_polarized()
