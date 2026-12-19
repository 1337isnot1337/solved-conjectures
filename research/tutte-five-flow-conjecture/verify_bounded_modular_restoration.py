"""Count actual integer five-flows through two alternating stages on a ring."""

from functools import lru_cache
from itertools import product

UNITS = (1, 2, 3, 4)
STATES = tuple(product(UNITS, repeat=2))
N = len(STATES)


def identity():
    return [[int(i == j) for j in range(N)] for i in range(N)]


def multiply(left, right):
    out = [[0] * N for _ in range(N)]
    for i, row in enumerate(left):
        for k, value in enumerate(row):
            if value:
                for j, other in enumerate(right[k]):
                    if other:
                        out[i][j] += value * other
    return out


@lru_cache(maxsize=None)
def block(repeats, observations=()):
    out = identity()
    for time in range(repeats):
        observed = [(kind, x) for t, kind, x in observations if t == time]
        step = []
        for a, b in STATES:
            row = []
            for c, d in STATES:
                lateral = (a - c) % 5
                allowed = lateral != 0 and (a + b - c - d) % 5 == 0
                values = {'lateral': lateral, 'outgoing': c}
                row.append(int(allowed and all(values[kind] == x for kind, x in observed)))
            step.append(row)
        out = multiply(out, step)
    return out


def count(repeats, joining, probes=(), seam=()):
    """Take the trace around six rails, summing both stage-seam variables per rail."""
    ring = identity()
    seam = dict(seam)
    shifts = (joining, 0, 0, -joining, 0, 0)
    for wire in range(6):
        neighbor = (wire + 1) % 6
        data = tuple((t, kind, x) for pos, t, kind, x in probes if pos == wire)
        transfer = block(repeats, data)
        factor = []
        for a, b in STATES:
            row = []
            for c, d in STATES:
                if wire in seam and seam[wire] != a:
                    value = 0
                elif wire % 2 == 0:
                    value = transfer[STATES.index((a, c))][STATES.index((b, d))]
                else:
                    end = ((a + shifts[wire]) % 5, (c + shifts[neighbor]) % 5)
                    value = transfer[STATES.index((b, d))][STATES.index(end)] if 0 not in end else 0
                row.append(value)
            factor.append(row)
        ring = multiply(ring, factor)
    return sum(ring[i][i] for i in range(N))


def check(modulus, repeats):
    transfer = block(repeats)
    assert all((transfer[i][j] - int(i == j)) % modulus == 0
               for i, j in product(range(N), repeat=2))
    ordinary = count(repeats, 0)
    restored = sum(count(repeats, t) for t in UNITS)
    assert ordinary % modulus == 4 ** 6 % modulus and restored > 0 and restored % modulus ** 3 == 0

    # Marked rails 0 and 3 have projected distance three. One observed block
    # at 0 and another at 3 belong to disjoint components in the quotient.
    probes_a = (0, 1, 'lateral', 2)
    probes_b = (3, 0, 'outgoing', 4)
    measurements = (probes_a, probes_b)
    for a, b in STATES:
        lhs = count(repeats, 0, measurements, ((0, a), (3, b))) * ordinary
        rhs = count(repeats, 0, (probes_a,), ((0, a),)) * count(repeats, 0, (probes_b,), ((3, b),))
        assert (lhs - rhs) % modulus == 0
    # Integer expansion requires three activated blocks to span the marks.
    # All two-replica minors share that factor, less one order per probe.
    minor_count = 0
    for pins in ((), (probes_a,), measurements):
        target = modulus ** (3 - len(pins))
        for t in UNITS:
            assert count(repeats, t, pins) % target == 0
        table = {(a, b): count(repeats, 0, pins, ((0, a), (3, b))) for a, b in STATES}
        for a, aa in STATES:
            for b, bb in STATES:
                if a < aa and b < bb:
                    assert (table[a, b] * table[aa, bb] - table[a, bb] * table[aa, b]) % target == 0
                    minor_count += 1
    assert minor_count == 108
    for p, q in ((0, 1), (0, 3), (2, 5)):
        for x, y in STATES:
            probe = ((p, 0, 'lateral', x), (q, 1, 'outgoing', y))
            assert count(repeats, 1, probe) % modulus == 0
    print(f"mod {modulus}, {repeats} switches per block: "
          f"native residue {ordinary % modulus}, positive restored count ({len(str(restored))} digits), "
          "16 factorizations, 108 higher-order minors, 60 pinned-restoration checks")


if __name__ == '__main__':
    check(5, 4)
    check(25, 20)
    check(7, 6)
