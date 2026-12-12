"""Verify physical periods, private directions and cap extensions on the torus."""

from collections import Counter

from verify_matching_switch_wires import rank5


def torus_rows(unit, delta):
    size = len(unit)
    pair = [(unit[i] + unit[(i + 1) % size] + delta) % 5 for i in range(size)]
    triple = [(pair[i] + unit[(i + 2) % size]) % 5 for i in range(size)]
    assert all(triple[i] == (unit[i] + pair[(i + 1) % size]) % 5 for i in range(size))
    return pair, triple


def enumerate_period(total, delta):
    size = 11
    cap = [set() for _ in range(4)]
    sectors = [Counter() for _ in range(3)]
    private = Counter()
    full = 0

    def extend(prefix, zeros):
        nonlocal full
        if len(prefix) < size - 1:
            for x in range(5):
                next_zeros = zeros + (x == 0)
                if prefix:
                    next_zeros += (prefix[-1] + x + delta) % 5 == 0
                if len(prefix) > 1:
                    next_zeros += (prefix[-2] + prefix[-1] + x + delta) % 5 == 0
                if next_zeros <= 1:
                    extend(prefix + [x], next_zeros)
            return
        x = prefix + [(total - sum(prefix)) % 5]
        y, z = torus_rows(x, delta)
        all_edges = x + y + z
        lost = all_edges.count(0)
        if lost > 1:
            return
        face = (x[0], y[1], (-z[0]) % 5)
        assert sum(face) % 5 == 0
        if lost == 0:
            full += 1
            cap[0].add(face)
            return
        if 0 in face:
            cap[1 + face.index(0)].add(face)
        private[all_edges.index(0) // size] += 1
        if not x[0]:
            sectors[0][z[0], (-y[-2]) % 5] += 1
        if not y[0]:
            sectors[1][z[0], (-x[-1]) % 5] += 1
        if not z[0]:
            sectors[2][x[0], y[0]] += 1

    extend([], 0)
    return full, cap, sectors, private


def check_neutral_span():
    for i, string in enumerate(("00123041234", "01023140234", "01203140234")):
        phi = list(map(int, string))
        unit = [(phi[(j + 1) % 11] - phi[j]) % 5 for j in range(11)]
        pair, triple = torus_rows(unit, 0)
        vals = unit + pair + triple
        assert vals.count(0) == 1 and vals.index(0) == 11 * i
        if i == 0:
            assert rank5([unit[k:] + unit[:k] for k in range(11)]) == 10


def check_affine_bound():
    # Every linear direction/translate in F5^3 for the cycle space of K4.
    from itertools import product

    from verify_six_flow_matching_repair import circulation_basis, circulate

    basis = circulation_basis([(i, j) for i in range(4) for j in range(i + 1, 4)], 4)
    columns = list(zip(*basis))
    points = list(product(range(5), repeat=3))
    rows = {p for p in points if all(x % 5 for x in circulate(columns, p))}
    for v in points:
        if not any(v) or next(x for x in v if x) != 1:
            continue
        for value in range(5):
            plane = [p for p in points if sum(a*b for a, b in zip(p, v)) % 5 == value]
            assert sum(p in rows for p in plane) <= 4 * 3
        for p in points:
            line = {tuple((a + t*b) % 5 for a, b in zip(p, v)) for t in range(5)}
            assert len(line & rows) <= 4


if __name__ == "__main__":
    check_neutral_span()
    check_affine_bound()
    expected = {(0, 0): 0, (1, 0): 529, (0, 1): 2574, (1, 1): 2476,
                (2, 1): 1694, (3, 1): 1870, (4, 1): 2080}
    words = {(a, b) for a in range(1, 5) for b in range(1, 5)}
    for period, target in expected.items():
        total, delta = period
        full, cap, sectors, private = enumerate_period(total, delta)
        assert full == target and len(private) == 3
        assert [set(tally) for tally in sectors] == [
            words, words, {(a, b) for a, b in words if (b - a) % 5 != delta}]
        assert [len(group) for group in cap] == [12 if target else 0, 4, 4, 4]
        if period == (0, 0):
            assert [sum(tally.values()) for tally in sectors] == [360, 288, 168]
        print(period, full, [len(tally) for tally in sectors])
