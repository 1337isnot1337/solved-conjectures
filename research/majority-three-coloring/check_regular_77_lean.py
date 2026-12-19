"""Check the arithmetic of the 77–78 list proof, using only the standard library.

Read the 25 single-target plans and compare the Lean sparse coefficients
with regular-paired.txt. Recompute every inner multiplier and all losses
by forward differences, independently of Lean's packed inequalities.
"""

import re
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean" / "Conjectures" / "MajorityRegular"
X, Y, W = (Q(a, 10**7) for a in (13100, 3067, 3210))
L, L0 = Q(21, 20), Q(105065, 100000)
K, K0 = Q(1075, 1000), Q(1076, 1000)
R, R0, RHO = Q(10264, 10000), Q(10268, 10000), Q(17, 20)
P, INC = 1 / (1 - X), 1 + W / (1 - X)
CAP = {m: Q(a, 100) for m, a in enumerate((3980, 3680, 3500, 3380, 3240, 3038), 71)}
WEIGHT = dict(enumerate((786, 1054, 1419, 1902, 2504, 3210), 71))
SCALE = 10**5
DEN, VOL, TWO = 10**18, 3**76, 2**38


def layer(m, j):
    return comb(m, j) * 2 ** (m - j)


def levels(m, j):
    return sum(layer(m, i) for i in range(j + 1))


def shift(n, r):
    """Compute the shifts by binomial sums, then verify the integer recursion."""
    g = [Q(0)] + [Q(levels(n, j), (n - j) * layer(n, j)) for j in range(r)]
    assert min(g) == 0 and max(g) == g[r]
    assert all((n - j) * g[j + 1] == 1 + 2 * j * g[j] for j in range(r))
    assert all(factorial(80) % x.denominator == 0 for x in g)
    return g


def plans():
    """Read the 25 intervals in their Lean order from m = 76 down to 71."""
    rows = (LEAN / "PairedTransfer.lean").read_text().split("def cash")[0]
    data = re.findall(r"f ⟨([0-9,]+)⟩", rows)
    assert len(data) == 25
    m, lo = 76, 0
    for line in data:
        hi, *values = map(int, line.split(","))
        assert 0 <= lo <= hi < m and len(values) == 10 and 71 <= m <= 76
        yield m, lo, hi, values
        lo = hi + 1
        if lo == m:
            m, lo = m - 1, 0
    assert (m, lo) == (70, 0)


def plan(m, lo, hi, values):
    pay = dict(zip((0, 5, 13, 14, 15), values[:5]))
    reserves = dict(enumerate(values[5:], 32))
    assert all(0 <= x <= SCALE for x in reserves.values())
    # Bottom layer, all hit counts and widths on m-16 remaining sites.
    grid = [pay[15]] * (m - 15)
    cost = grid[:]
    for d in reversed(range(15)):
        n = m - 1 - d
        assert len(grid) == len(cost) == n

        def share(j):
            if j + d >= 37:
                return SCALE
            return reserves.get(j + d, 0) if d == 10 else 0

        miss = [v * share(j) // SCALE for j, v in enumerate(grid)]
        hit = [3 * v - 2 * r for v, r in zip(grid, miss)]
        assert all(0 <= r <= v and h + 2 * r == 3 * v for h, r, v in zip(hit, miss, grid))
        hit.insert(0, 0)
        miss.append(0)
        paid = pay.get(d, 0)
        grid = [paid + (j * hit[j] + max(0, n - j - hi) * miss[j]) // n for j in range(n + 1)]
        cost = [
            paid
            + ceil(
                L * (w * RHO * (cost[w - 1] if w else 0) + (n - w) * (cost[w] if w < n else 0)) / n
            )
            for w in range(n + 1)
        ]
    g = shift(m, 38)
    assert all(grid[j] >= SCALE * m * g[j + 1] for j in range(38))
    for w in range(lo, hi + 1):
        # Check the rounded recursion against the exact expected cost.
        def discount(d):
            return sum(comb(w, i) * comb(m - 1 - w, d - i) * RHO**i for i in range(d + 1)) / comb(
                m - 1, d
            )

        exact = sum(v * L**d * discount(d) for d, v in pay.items())
        assert exact <= cost[w] <= SCALE * CAP[m]
    return max(cost[lo : hi + 1])


def single():
    assert 0 < W < X < 1 and P**2 * INC**156 <= 2
    assert P * INC**77 <= R
    for n, bound, free in [(77, L, K), (78, L0, K0)]:
        direct = 1 + 2 * X * P + n * (2 * Y * P**2)
        assert direct <= bound and (3 * bound - 1) / 2 <= free
        # Diagnostics for this choice of parameters. Both easier estimates
        # overspend the two-label budget even at 77 active predecessors.
        separate = P**2 * INC ** (2 * n)
        full = 1 + 2 * X * P + n * (2 * (K / L) * W * P**2)
        assert min(separate, full) > bound
        print(
            "predecessors",
            n,
            "two-label price in 1e-9, direct rounded up",
            ceil(direct * 10**9),
            "product and two singles rounded down",
            int(separate * 10**9),
            int(full * 10**9),
        )
    assert K / L == Q(43, 42) and K / L * W + Y * RHO <= 2 * Y
    costs = defaultdict(list)
    for m, lo, hi, values in plans():
        costs[m].append(plan(m, lo, hi, values))
    assert set(costs) == set(CAP)
    weights = [Q(0)] * 38
    for m in range(38, 77):
        base = Q(layer(m, 38), 9 * levels(m, 38)) * L * L0
        if m < 71:
            n = m - 21
            need = base * L**21 * (1 + n * shift(n, 17)[-1] * (L - 1))
            units = int(10**7 * need) + 1
        else:
            need = base * (1 + CAP[m] * (L - 1))
            units = WEIGHT[m]
            print(
                "m",
                m,
                "maximum tariff / 1e5",
                max(costs[m]),
                "cap / 1e5",
                int(SCALE * CAP[m]),
                "required weight rounded up / 1e7",
                ceil(10**7 * need),
            )
        assert need <= Q(units, 10**7)
        weights.append(Q(units, 10**7))
    for m, w in enumerate(weights):
        assert w <= W * RHO ** (76 - m)
        assert sum(weights[: m + 1]) <= X * RHO ** (76 - m)
        if m < 76:
            assert (K / L) * w <= Y * RHO ** (76 - m)
    assert sum(weights) == Q(13003, 10**7)
    print("weights 38 through 76 in units of 1e-7")
    print(*(int(w * 10**7) for w in weights[38:]))
    print("sum", sum(weights), "<=", X)
    print("one-label price rounded up in 1e-9", ceil(P * INC**77 * 10**9))


# A mode is the set of labels hidden by the mark. Twice the symmetrized
# comparison is used throughout, including for label 2.
MARKS = [
    ((2,), 0, 3244342683347),
    ((2,), 3, 7323474333217),
    ((2,), 4, 2771782061090),
    ((0,), 11, 5049349753166),
    ((1, 2), 10, 1263297419430),
    ((1, 2), 11, 11626650996027),
    ((1, 2), 13, 3270921995137),
]
BASE = 2303470247368676000
SWAP = (1, 0, 2)
AXES = [list(combinations(range(3), r)) for r in (1, 2, 3)]


def data():
    """Decode the sparse decimal rows. Include both orders of the two targets."""
    text = (LEAN / "ProfileData.lean").read_text().split("def entries : ℕ → ℕ\n")[1]
    encoded = text.split("  | _ => 0")[0].splitlines()
    table = defaultdict(int)
    basis = AXES[0] + AXES[1]
    previous = -1
    for line in encoded:
        match = re.fullmatch(r"  \| (\d+) => (\d+)", line)
        assert match
        index, value = map(int, match.groups())
        assert previous < index < 6 * 77
        previous = index
        d, i = divmod(index, 77)
        axes = basis[d]
        value, count = divmod(value, 100)
        for _ in range(count):
            value, term = divmod(value, 10**14)
            v, j = divmod(term, 100)
            k = 76 - len(axes) - i - j
            assert k >= 0 and v > 0
            table[(i, j, k), axes] += v
            table[(j, i, k), tuple(sorted(SWAP[a] for a in axes))] += v
        assert value == 0
    source = HERE / "regular-paired.txt"
    ref, marks = defaultdict(int), []
    for line in source.read_text().splitlines():
        tag, *xs = line.split()
        if tag == "base":
            assert int(xs[0]) == 1002602898173
        elif tag == "mark":
            mode, d, v = xs
            axes = {"one0": (0,), "one2": (2,), "both0": (1, 2)}[mode]
            marks.append((axes, int(d), int(v)))
        else:
            i, j, k, *axes, v = map(int, xs)
            assert len(axes) == {"first": 1, "second": 2}[tag]
            ref[(i, j, k), tuple(sorted(axes))] += v
            ref[(j, i, k), tuple(sorted(SWAP[a] for a in axes))] += v
    assert ref == table and sorted(marks) == sorted(MARKS)
    print("checked the conversion from regular-paired.txt")
    return table


def profiles(n):
    for i in range(n + 1):
        for j in range(n + 1 - i):
            yield i, j, n - i - j


def counts(axes, d, p):
    """Number of ternary words giving profile p after d marks."""
    stars = 76 - sum(p)
    if len(axes) == 1:
        x = axes[0]
        other = sum(p) - p[x]
        return comb(d, stars) * comb(76 - d, p[x]) * comb(other, p[(x + 1) % 3])
    i, j = axes
    return comb(d, stars) * 2**stars * comb(76 - d, p[i] + p[j]) * comb(p[i] + p[j], p[i])


def paired():
    # Accumulate the signed slack forward. All entries have common
    # denominator TWO * VOL * DEN. No negative residual is discarded.
    tab = data()
    slack = defaultdict(int)
    assert BASE == 1002602898173 * 10**6 + sum(
        v * (26800 if len(axes) == 1 else 50000) for axes, d, v in MARKS
    )
    for axes, d, v in MARKS:
        fee = 1026800 if len(axes) == 1 else 1050000
        for labels in (axes, tuple(SWAP[a] for a in axes)):
            for t, factor in ((d, -fee), (d + 1, 10**6)):
                total = 0
                for n in range(76 - t, 77):
                    for p in profiles(n):
                        count = counts(labels, t, p)
                        total += count
                        slack[p] += v * factor * count
                assert total == VOL
    for p in profiles(76):
        i, j, k = p
        slack[p] += 2 * BASE * comb(76, i) * comb(j + k, j)

    def subtract_difference(p, axes, v):
        assert v >= 0 and sum(p) + len(axes) <= 76
        for r in range(len(axes) + 1):
            for subset in combinations(axes, r):
                q = tuple(x + (a in subset) for a, x in enumerate(p))
                slack[q] -= (-1) ** r * v

    # Compare the place-value recurrence in ProfileGrid with ordinary
    # integer arithmetic on triples. Each word has space for 77 x 77 cells.
    x, y = 2 ** (256 * 77), 2**256
    total = x + y + 1
    levels_by_size = defaultdict(int)
    seen = 0
    for n in range(62, 74):
        t = 76 - n
        word = (
            total * levels_by_size[n - 1]
            - (x * y + x + y) * levels_by_size[n - 2]
            + x * y * levels_by_size[n - 3]
        )
        for axes, d, v in MARKS:
            for size, rate in [(d, -(1026800 if len(axes) == 1 else 1050000)), (d + 1, 1000000)]:
                if size < t:
                    continue
                for mask in (axes, tuple(SWAP[a] for a in axes)):
                    letters = sum(z for a, z in enumerate((x, y, 1)) if a not in mask)
                    word += (
                        v
                        * rate
                        * comb(size, t)
                        * len(mask) ** t
                        * total ** (76 - size)
                        * letters ** (size - t)
                    )
        raw = bytearray(77 * 77 * 32)
        for p in profiles(n):
            i, j, _ = p
            v = slack[p]
            assert 0 <= v < 2**256
            start = (77 * i + j) * 32
            raw[start : start + 32] = v.to_bytes(32, "little")
            subtract_difference(p, (0, 1, 2), v)
            assert slack[p] == 0
            seen += 1
        assert word == int.from_bytes(raw, "little")
        levels_by_size[n] = word
    assert seen + sum(comb(n + 2, 2) for n in (74, 75, 76)) == 37415
    print("checked interior coefficients on", seen, "profiles")
    for (p, axes), v in tab.items():
        subtract_difference(p, axes, v * 10**6 * VOL)
    for p in slack:
        slack[p] *= TWO
    for j in range(39):
        for p in ((38, j, 38 - j), (j, 38, 38 - j)):
            slack[p] -= DEN * VOL * comb(38, j)
    unit = TWO * VOL * DEN
    loss = [sum(max(0, -slack[p]) for p in profiles(n)) for n in range(77)]
    limits = [0] * 74 + [1, 2, 1]
    assert all(z * 10**6 <= l * unit for z, l in zip(loss, limits))
    print(
        "losses for 74, 75, 76 rounded up in 1e-9", *(ceil(Q(z * 10**9, unit)) for z in loss[-3:])
    )
    one = sum(v for axes, d, v in MARKS if len(axes) == 1)
    earlier = Q(BASE, DEN) - (R0 - R) * Q(one, 10**12)
    assert earlier <= Q(22962, 10000)
    assert K**76 <= 400
    factor = Q(22962, 10000) + Q(sum(limits) * 400, 2 * 10**6)
    assert factor == Q(2297, 1000)
    need = Q(layer(76, 38), 9 * VOL) * factor * K * K0
    print("paired charge per test rounded up in 1e-12", ceil(10**12 * need), "<=", int(10**12 * Y))
    assert need <= Y


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    single()
    paired()
    print("PASS degree 77 and 78")
