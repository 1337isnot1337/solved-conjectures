"""Finite checks for the seven-cycle proof. Standard-library Python 3."""

from itertools import combinations, product


def arithmetic():
    for n in range(5, 5001):
        m = n // 2
        p, q = m - 1 + n % 2, m + 2
        assert p + q == n + 1
        edges = (p * (p - 1) + q * (q - 1)) // 2
        assert edges - (1 - n % 2) == n * n // 4 + 1
        assert 4 * q * (q - 1) <= n * n + 8 * n
    # Scale all fractions by h. Test the charge estimates including equality.
    h = 400
    for a, b in product(range(h // 2 + 1), repeat=2):
        delta = h // 2 - abs(a - b)
        assert 2 * (4 * a * b + h * (h // 2 - a - b)) >= h * delta
        assert abs(h // 2 - a - b) <= delta
        assert (h // 2 - b) * h - b * (h - 2 * b) == 2 * (h // 2 - b)**2
        if a + b >= h // 2:
            assert 16 * ((a + b) * (h // 2) - a * b) >= 3 * h**2
    print("Both parities and 40,401 rational charge/cut cases passed.")


def check_pair(edges, first, second):
    """Search directly for a simple seven-cycle with the two specified edges."""
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    target = frozenset(second)
    assert first[1] in adj[first[0]] and second[1] in adj[second[0]]

    def visit(path, forced):
        if len(path) == 7:
            return path[0] in adj[path[-1]]
        options = adj[path[-1]].difference(path)
        if len(path) in forced:
            options.intersection_update([forced[len(path)]])
        else:
            options.difference_update(target)
        return any(visit(path + (w,), forced) for w in options)

    for i in range(1, 7):
        for u, v in [second, second[::-1]]:
            forced = {i: u, (i + 1) % 7: v}
            if all(forced.get(j, first[j]) == first[j] for j in (0, 1)):
                if visit(first, forced):
                    return
    raise AssertionError((first, second))


def density():
    from fractions import Fraction as F
    for i in range(1, 50):
        s = F(i, 100)
        a, v, c = s * (1 - s), s**2, 1 - 2*s
        q = c**2 / 2 + a**2 + v**2 + 2*a*c + 2*a*v
        assert q == F(1, 2) - 3*s**2 + 4*s**3
        u = 2*v
        defect = F(1, 2) - q - u + u**2
        assert defect == (s * (1 - 2*s))**2
        assert u * (u + s*(1 - 2*s)) / 2 == a*v + v**2 == s**3
    print("The five-clique construction attains the scalar bound at 49 densities.")


def core_checks():
    """Enumerate small weighted walk graphs and optimize the cut clique directly."""
    n = 5
    vertices = range(n)
    full = (1 << n) - 1
    subsets = range(full + 1)
    members = [[i for i in vertices if s >> i & 1] for s in subsets]
    edges = list(combinations(vertices, 2))
    cases = nonzero = tight = 0
    # A loop at a type models a clique of clones in the dense limit,
    # counting its mass squared over two. Also test ordinary simple graphs.
    for bits, loops in product(range(1 << len(edges)), (False, True)):
        adj = [int(loops) << i for i in vertices]
        for k, (i, j) in enumerate(edges):
            if bits >> k & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        neigh = [0] * (full + 1)
        for s in subsets:
            for i in members[s]:
                neigh[s] |= adj[i]
        two = [neigh[a] for a in adj]
        three = [neigh[a] for a in two]
        joint = [s for s in subsets if s and
                 all(s & two[i] & three[i] == s for i in members[s])]
        if not joint:
            continue
        cliques = [s for s in subsets if
                   all(s & (two[i] | three[i] | (1 << i)) == s for i in members[s])]
        for weights in ((1, 1, 1, 1, 1), (1, 3, 2, 5, 2)):
            mass = [sum(weights[i] for i in m) for m in members]

            def twice_missing(s):
                return sum(weights[i] * mass[s & ~adj[i]] for i in members[s])

            m = max(mass[j] for j in joint)
            maxima = [j for j in joint if mass[j] == m]
            D2 = twice_missing(full) - 2*m*(mass[full] - m)
            assert D2 >= 0
            for core in subsets:
                if not any(core & j == j for j in maxima):
                    continue
                free = full ^ core
                u, f = mass[free], mass[core] - m
                h2 = twice_missing(core) - 2*m*f
                b2 = twice_missing(free)
                assert h2 >= 0
                # Exhaustively choose the clique, without simulating clocks.
                p = [weights[i] * max(0, mass[core & adj[i]] - f)
                     for i in vertices]
                loss = min(sum(p[i] for i in members[free & ~s]) for s in cliques)
                assert 8*loss**2 <= h2*u**2
                assert 4*loss**2 <= h2*b2
                assert 2*max(0, 2*loss - b2)**2 <= u**2 * D2
                for i in members[free]:
                    rivals = free & ~(two[i] | three[i] | (1 << i))
                    a = max(0, mass[core & adj[i]] - f)
                    b = max(0, mass[core & neigh[rivals]] - f)
                    assert 2*a*b <= h2
                cases += 1
                nonzero += int(loss > 0)
                tight += int(any(j & free for j in maxima))
    assert nonzero and tight
    print(f"Checked {cases} cores, {nonzero} with positive loss and {tight} with a tight enlargement.")


def templates():
    # Test selected edges in sparse examples of the two cut configurations.
    a, b = list(range(8)), list(range(8, 16))
    cut = list(product(a, b))
    x, y, z = 16, 17, 18
    cases = 0
    for edges, family in (
        (cut + [(x, y)] + list(product([x, y], b[:4])), list(product(a, b[:4]))),
        (cut + list(product([x], a[:4] + b[:4])),
         [(u, v) for u, v in cut if u < 4 or v < 12]),
    ):
        for first, second in combinations(family, 2):
            check_pair(edges, first, second)
            cases += 1

    # Few connectors suffice. Give the exceptional vertices almost
    # disjoint neighborhoods to avoid relying on unintended shortcuts.
    base = list(combinations(a, 2)) + list(combinations(b, 2))
    mixed = base + list(product([x], a[:3] + b[:3]))
    mixed += list(product([z], [0, 6, 7, 14, 15]))
    for targets, seconds in (
        (a[3:6], [(y, 3)]),
        (a[3:6] + b[3:6], [(y, 11)]),
        (b[1:5], [(y, 9), (y, 11)]),
        ([], [(1, 2), (0, 1), (8, 9), (11, 12), (x, 8)]),
    ):
        for second in seconds:
            check_pair(mixed + list(product([y], targets)), (x, 0), second)
            cases += 1

    bridge = base + [(0, 8), (1, 8), (2, 8), (0, 9), (0, 10), (1, 9)]
    bridge += list(product([x], a[:3]))
    for second in [(0, 1), (1, 2), (x, 0), (x, 1), (0, 9), (1, 8), (1, 9)]:
        check_pair(bridge, (0, 8), second)
        cases += 1
    print(f"Found common simple seven-cycles for {cases} edge pairs in test graphs.")


if __name__ == "__main__":
    arithmetic()
    density()
    core_checks()
    templates()
