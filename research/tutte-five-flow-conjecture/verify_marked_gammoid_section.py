"""Compare finite-field transfer minors and marked determinant sections to native loads."""

from itertools import combinations, product
from math import comb, factorial
from random import Random

from verify_two_vacancy_interpolation import compare, cut_intervals, cycle_space, physical_rows


def determinant(matrix, p):
    a = [row[:] for row in matrix]
    value = 1
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j] % p), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            value = -value
        pivot = a[j][j] % p
        value = value * pivot % p
        inverse = pow(pivot, -1, p)
        for i in range(j + 1, len(a)):
            c = a[i][j] * inverse % p
            if c:
                for k in range(j + 1, len(a)):
                    a[i][k] = (a[i][k] - c * a[j][k]) % p
    return value % p


def solve_transfer(q, inputs, outputs, p):
    """Read the output rows of the solutions to Q X = the inlet unit columns."""
    n = len(q)
    a = [row + [int(i == k) for k in inputs] for i, row in enumerate(q)]
    for j in range(n):
        i = next((i for i in range(j, n) if a[i][j] % p), None)
        if i is None:
            return None
        a[i], a[j] = a[j], a[i]
        inv = pow(a[j][j] % p, -1, p)
        a[j][j:] = [x * inv % p for x in a[j][j:]]
        for i in range(n):
            if i != j and a[i][j]:
                c = a[i][j]
                a[i][j:] = [(x - c * y) % p for x, y in zip(a[i][j:], a[j][j:])]
    return [a[i][n:] for i in outputs]


class Wiring:
    def __init__(self, n, arcs):
        self.n = n
        self.arcs = arcs
        div = [0] * n
        for tail, head, cap, _ in arcs:
            div[tail] += cap
            div[head] -= cap
        self.sources = [v for v, d in enumerate(div) if d == 5]
        self.sinks = [v for v, d in enumerate(div) if d == -5]
        assert len(self.sources) == len(self.sinks) and set(div) <= {-5, 0, 5}
        tail, head, capacity, _ = arcs[0]
        assert capacity == 4
        self.in_owner = [v for v in self.sources for _ in range(5)] + [head] * 4
        self.out_owner = [v for v in self.sinks for _ in range(5)] + [tail] * 4
        self.width = len(self.in_owner)
        self.inputs = list(range(self.width))
        wires = [(None, v) for v in self.in_owner]
        self.native = []
        for a, b, cap, _ in arcs[1:]:
            self.native.append(list(range(len(wires), len(wires) + cap)))
            wires.extend([(a, b)] * cap)
        self.outputs = list(range(len(wires), len(wires) + self.width))
        wires.extend((v, None) for v in self.out_owner)
        self.wires = wires
        self.transitions = [(i, j) for i, (_, v) in enumerate(wires) if v is not None
                            for j, (w, _) in enumerate(wires) if v == w]

    def matrix(self, weights, p):
        n = len(self.wires)
        q = [[int(i == j) for j in range(n)] for i in range(n)]
        for (source, target), weight in weights.items():
            q[target][source] = (q[target][source] - weight) % p
        return q

    def subsets(self, owners, groups, mark):
        ordinary = len(owners) - 4
        return [i for i, owner in enumerate(owners[:ordinary]) if owner in groups] + list(
            range(ordinary, ordinary + mark))

    def profiles(self):
        for count in range(len(self.sources) + 1):
            for plus in combinations(self.sources, count):
                for minus in combinations(self.sinks, count):
                    div = tuple(5 * ((v in plus) - (v in minus)) for v in range(self.n))
                    for mark in range(5):
                        yield ((div, mark), self.subsets(self.in_owner, plus, mark),
                               self.subsets(self.out_owner, minus, mark))

    def route_witness(self, load, ins, outs):
        """Pair chosen wires locally, follow inlet paths and discard unused cycles."""
        inside = [w for segment, count in zip(self.native, load[1:]) for w in segment[:count]]
        active = set(inside) | {self.inputs[i] for i in ins} | {self.outputs[i] for i in outs}
        successor = {}
        for v in range(self.n):
            incoming = sorted(w for w in active if self.wires[w][1] == v)
            outgoing = sorted(w for w in active if self.wires[w][0] == v)
            assert len(incoming) == len(outgoing)
            successor.update(zip(incoming, outgoing))
        route = {}
        ends = []
        for i in ins:
            w = self.inputs[i]
            while w in successor:
                z = successor[w]
                assert (w, z) not in route
                route[w, z] = 1
                w = z
            ends.append(w)
        assert set(ends) == {self.outputs[j] for j in outs}
        return route


def minor(b, ins, outs, p):
    return determinant([[b[j][i] for i in ins] for j in outs], p)


def determinant_value(b, x, y, p):
    """Direct evaluation of det(I + D_out B D_in B^t)."""
    size = len(b)
    return determinant([[(int(j == k) + y[j] * sum(b[j][i] * x[i] * b[k][i]
                        for i in range(size))) % p for k in range(size)]
                        for j in range(size)], p)


def native_witnesses(w):
    found = {}
    for load in cycle_space(w.n, w.arcs):
        div = [0] * w.n
        for (a, b, _, _), amount in zip(w.arcs, load):
            div[a] += amount
            div[b] -= amount
        found.setdefault((tuple(div), load[0]), load)
    assert set(found) == cut_intervals(w.n, w.arcs)
    return found


def common_specialization(w, witnesses):
    rng = Random(371)
    p = 1009
    k = len(w.sources)
    assert p > 1 + 5 * comb(2 * k, k)
    for _ in range(30):
        weights = {edge: rng.randrange(p) for edge in w.transitions}
        q = w.matrix(weights, p)
        b = solve_transfer(q, w.inputs, w.outputs, p)
        if b is None:
            continue
        found = {profile for profile, ins, outs in w.profiles() if minor(b, ins, outs, p)}
        assert found <= witnesses.keys()
        if found == witnesses.keys():
            break
    else:
        raise AssertionError('no common specialization in the fixed sample')
    dq = determinant(q, p)
    # Jacobi complementary minor: delete inlet rows and outlet columns from Q.
    for profile, ins, outs in w.profiles():
        if profile not in witnesses:
            continue
        removed_rows = {w.inputs[i] for i in ins}
        removed_cols = {w.outputs[j] for j in outs}
        complement = [[v for j, v in enumerate(row) if j not in removed_cols]
                      for i, row in enumerate(q) if i not in removed_rows]
        sign = (-1) ** (sum(removed_rows) + sum(removed_cols))
        assert determinant(complement, p) == sign * dq * minor(b, ins, outs, p) % p
    return weights


def field_five(w, witnesses):
    """A path-only specialization isolates each witness, with all ordinary tags one."""
    least = {}
    for key, ins, _ in w.profiles():
        if key in witnesses:
            least[key[1]] = min(least.get(key[1], w.width), len(ins))
    for key, ins, outs in w.profiles():
        if key not in witnesses:
            continue
        edges = w.route_witness(witnesses[key], ins, outs)
        q = w.matrix(edges, 5)
        b = solve_transfer(q, w.inputs, w.outputs, 5)
        assert determinant(q, 5) == 1 and minor(b, ins, outs, 5) in (1, 4)
        assert all(sum(row) <= 1 for row in b) and all(sum(col) <= 1 for col in zip(*b))
        # Connected components of participating ordinary and forced marked groups.
        ordinary = w.width - 4
        blocks = {}
        for i in ins:
            j = next(j for j in outs if b[j][i])
            left = ('in', i // 5) if i < ordinary else ('forced', 0)
            right = ('out', j // 5) if j < ordinary else ('forced', 0)
            joined = blocks.get(left, {left}) | blocks.get(right, {right})
            for a in joined:
                blocks[a] = joined
        free = {frozenset(c) for c in blocks.values() if ('forced', 0) not in c}
        mark = key[1]
        surviving = [minor(b, i, j, 5) for (_, qmark), i, j in w.profiles() if mark == qmark]
        assert sum(v != 0 for v in surviving) == 2 ** len(free)
        value = sum(v * v for v in surviving) % 5
        assert value == pow(2, len(free), 5) and value != 0
        if len(ins) == least[mark]:
            assert not free and value == 1


def root_filter(w, weights):
    """Independently filter determinant evaluations, with one five-port group per side."""
    assert len(w.sources) == 1
    p = 101
    roots = [x for x in range(1, p) if pow(x, 5, p) == 1]
    assert len(roots) == 5
    b = solve_transfer(w.matrix(weights, p), w.inputs, w.outputs, p)
    assert b is not None
    for mark in range(5):
        expected = 0
        for (_, q), ins, outs in w.profiles():
            if q == mark:
                expected += minor(b, ins, outs, p) ** 2 * 2 ** (len(ins) - mark) * 3 ** (len(outs) - mark)
        total = 0
        for omega, eta in product(roots, repeat=2):
            # The top coefficient of z^(2q) requires every chosen marked port.
            for z in range(2 * mark + 1):
                marked = [z] * mark + [0] * (4 - mark)
                x = [2 * omega] * 5 + marked
                y = [3 * eta] * 5 + marked
                total += (-1) ** z * comb(2 * mark, z) * determinant_value(b, x, y, p)
        normalizer = 25 * factorial(2 * mark)
        assert total % p == expected * normalizer % p


def euler_filter(w):
    """Check the formal Euler projection before identifying X^5 with X over F5."""
    assert len(w.sources) == 1
    rng = Random(761)
    for _ in range(100):
        q = w.matrix({edge: rng.randrange(5) for edge in w.transitions}, 5)
        b = solve_transfer(q, w.inputs, w.outputs, 5)
        if b is not None and any(minor(b, i, j, 5) for (_, mark), i, j in w.profiles()
                                 if mark == 1):
            break
    else:
        raise AssertionError('no nonzero marked Euler test in the fixed sample')
    # Enable only the first mark on each side. Its joint coefficient is z^2.
    terms = {}
    for k in range(7):
        for ins in combinations(range(6), k):
            for outs in combinations(range(6), k):
                val = minor(b, ins, outs, 5) ** 2
                a, c = int(5 in ins), int(5 in outs)
                key = k - a, k - c, a + c
                terms[key] = (terms.get(key, 0) + val) % 5
    for x, y, z in [(1, 4, 3), (2, 1, 4), (0, 3, 2)]:
        evaluated = sum(v * x ** a * y ** c * z ** k for (a, c, k), v in terms.items())
        assert evaluated % 5 == determinant_value(b, [x] * 5 + [z, 0, 0, 0],
                                                  [y] * 5 + [z, 0, 0, 0], 5)
        projected = sum(v * (1 - a ** 4) * (1 - c ** 4) * x ** a * y ** c
                        for (a, c, k), v in terms.items() if k == 2)
        compressed = sum(minor(b, i, j, 5) ** 2 * x ** (len(i) > 1) * y ** (len(j) > 1)
                         for (_, mark), i, j in w.profiles() if mark == 1)
        assert projected % 5 == compressed % 5


def native_case(graph, mark, a_index, b_index):
    links, _, states = physical_rows(10, graph, 0)
    u, v = links[mark]
    return Wiring(10, compare(links, states[mark, u][a_index], states[mark, v][b_index],
                              mark, u, v))


if __name__ == '__main__':
    petersen = ([(i, (i + 1) % 5) for i in range(5)] +
                [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, 5 + i) for i in range(5)])
    triangles = [(0, 1), (0, 3), (0, 4), (1, 4), (1, 8), (2, 4), (2, 7), (2, 8),
                 (3, 6), (3, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 9)]
    cases = [
        ('cyclic four-site network', Wiring(4, [(0, 1, 4, 0), (0, 2, 3, 1), (2, 1, 3, 2),
                                                (1, 3, 2, 3), (3, 0, 2, 4)]), set(range(5))),
        ('acyclic Petersen comparison', native_case(petersen, 0, 0, 0), {0, 4}),
        ('cyclic Petersen comparison', native_case(petersen, 2, 1, 1), {0, 4}),
        ('physical two-triangle comparison', native_case(triangles, 4, 0, 0), {0, 1, 3, 4}),
    ]
    for name, wiring, marks in cases:
        witnessed = native_witnesses(wiring)
        assert {q for _, q in witnessed} == marks
        weights = common_specialization(wiring, witnessed)
        field_five(wiring, witnessed)
        if name == 'acyclic Petersen comparison':
            full = tuple(cap for _, _, cap, _ in wiring.arcs)
            assert set(cycle_space(wiring.n, wiring.arcs)) == {(0,) * len(full), full}
        if name == 'cyclic four-site network':
            root_filter(wiring, weights)
            euler_filter(wiring)
        print(f'{name}: {len(witnessed)} feasible labelled profiles, marked loads {sorted(marks)}')
