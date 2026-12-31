"""Check paths with three different successive sole failures."""

from fractions import Fraction
from math import comb, floor
from pathlib import Path
from runpy import run_path
import sys


HERE = Path(__file__).resolve().parent
co = run_path(str(HERE / "cost-one.py"))


class Form:
    """Sparse rational linear form, using None for its constant term."""

    def __init__(self, value=0):
        self.coeff = {None: value} if value else {}

    def __add__(self, other):
        if not isinstance(other, Form):
            other = Form(other)
        out = Form()
        out.coeff = self.coeff.copy()
        for key, value in other.coeff.items():
            out.coeff[key] = out.coeff.get(key, 0) + value
        return out

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, scale):
        assert isinstance(scale, (int, Fraction))
        out = Form()
        out.coeff = {key: value * scale for key, value in self.coeff.items()}
        return out

    __rmul__ = __mul__
    __radd__ = __add__


def var(key):
    f = Form()
    f.coeff[key] = 1
    return f


class Rows:
    """The certificate lists inequalities first. Each expression is compared to zero."""

    def __init__(self):
        self.ineq = []
        self.eq = []

    def le(self, x, y):
        self.ineq.append(x - y)

    def equal(self, x, y):
        self.eq.append(x - y)


def price_problem(k, prices, data):
    y = 33 - 3 * k
    rows = Rows()
    eq = rows.equal
    le = rows.le
    # Mates in the large side, before and after deleting a triple.
    low, high = y - 17, 3 * (y - 1) // 2
    low1, high1 = max(0, y - 20), 3 * (y - 4) // 2
    h, D = var("H"), var("D")
    label_total = 528 - 9 * k * y // 2
    hmin = max(0, (label_total - comb(3 * k, 2) + 2) // 3)
    hmax = min(comb(y, 2), label_total)
    goal = Form()
    cases = list(co["hist"](k))
    size = comb(16, 3 * k // 2)
    mix = [var(("mix", i)) for i in range(len(cases))]
    eq(sum(mix), 1)
    total = [Form() for _ in range(7)]
    parts = {}
    closed = (k, k % 2, 3 * k // 2)
    types = [key for key in sorted(data) if key[0] == k]
    # A separate index None represents the specified failed colour.
    for key in types + [None]:
        signature = key or closed
        _, z, g = signature
        nr, nb = 1 - z, 3 * k - z - 2 * g
        ni = (y - nr - nb) // 2
        w = var(("w", key))
        eq(
            w,
            (
                1
                if key is None
                else sum(
                    Fraction(32 * row[z, g], size) * a for row, a in zip(cases, mix)
                )
            ),
        )
        info = data[signature]
        mass = info[-1, -1, -1]
        assert mass > 0
        # Other colours closing S cannot be successful.
        rate = (
            Fraction(mass, co["denominator"](*signature) * prices[k - 2])
            if key != closed
            else 0
        )
        classes = [t for t in range(13) if co["counts"](nr, nb, ni, t)]
        assert sum(co["counts"](nr, nb, ni, t) for t in classes) == comb(y, 3)
        assert sum(info[t, -1, -1] for t in classes) == mass * (11 - k)
        n = {t: var(("n", key, t)) for t in classes}
        H = sum(n.values())
        le(hmin * w, H)
        le(H, hmax * w)
        eq(n.get(12, Form()), w * nr * ni)

        # First moment of the number of forbidden blocks under the charge.
        excluded = Form()
        ep = Form()
        tr = Form()
        tp = Form()
        rl = Form()
        for t in classes:
            r, b, l, _ = co["decode"](t)
            nt = co["counts"](nr, nb, ni, t)
            excluded += Fraction(info[t, -1, -1], mass * nt) * n[t]
            le(n[t], nt * w)
            tr += r * n[t]
            tp += b * n[t]
            rl += l * n[t]
            ep += comb(b, 2) * n[t]
        for A, B in [(tr, nr), (tp, nb), (tp + tr, nb + nr)]:
            le(A, B * high * w)
            le(B * low * w, A)
            le(3 * H - (y - B) * high * w, A)
            le(A, 3 * H - (y - B) * low * w)
        le(rl, (2 + nr) * ni * w)
        le(ep, 3 * comb(nb, 2) * w)

        # Second moment. Both orders use the same disjoint pair variable.
        dd = Form()
        ur = Form()
        ul = Form()
        ub = Form()
        links = Form()
        for t in classes:
            r, b, l, f = co["decode"](t)
            nt = co["counts"](nr, nb, ni, t)
            q, q1, q2, q3 = (Form() for _ in range(4))
            ur1, ul1, ub1, ub2, ub3 = (Form() for _ in range(5))
            count_pairs = weight_pairs = 0
            for u in classes:
                v, x, j, _ = co["decode"](u)
                for a in range(f + 1):
                    n2 = comb(f, a) * co["counts"](nr - r, nb - b, ni - l - f, u, a)
                    assert info[t, u, a] == info[u, t, a]
                    count_pairs += n2
                    weight_pairs += info[t, u, a]
                    if n2 == 0:
                        assert not info[t, u, a]
                        continue
                    match = var(("p", key, min(t, u), max(t, u), a))
                    le(match, n2 * n[t])
                    excluded -= match * Fraction(info[t, u, a], 2 * mass * nt * n2)
                    q += match
                    q1 += a * match
                    q2 += comb(a, 2) * match
                    q3 += comb(a, 3) * match
                    ur1 += v * match
                    ul1 += j * match
                    ub1 += x * match
                    ub2 += comb(x, 2) * match
                    ub3 += v * x * match

            assert count_pairs == comb(y - 3, 3)
            assert weight_pairs == info[t, -1, -1] * (10 - k)
            # Bounds on partners of each triple, summed over its type.
            le(q, (hmax - max(1, 3 * low - 8)) * n[t])
            le((hmin - 3 * high + 2) * n[t], q)
            le(q1, f * high1 * n[t])
            le(f * low1 * n[t], q1)
            le(q2, 3 * comb(f, 2) * n[t])
            le(q3, n[t])
            for count, qty in [
                (ur1, nr - r),
                (ub1, nb - b),
                (ur1 + ub1, nr - r + nb - b),
            ]:
                le(count, high1 * qty * n[t])
                le(low1 * qty * n[t], count)
                le(3 * q - (y - 3 - qty) * high1 * n[t], count)
                le(count, 3 * q - (y - 3 - qty) * low1 * n[t])
            le(ul1, (2 + nr - r) * (ni - l - f) * n[t])
            le(ub2, 3 * comb(nb - b, 2) * n[t])
            le(ub3, 2 * (nr - r) * (nb - b) * n[t])
            dd += q
            ur += r * q
            ul += l * q
            ub += b * q
            links += q1

        coeff = 1 - Fraction(9, y)
        le(dd, (8 + (hmax + hmin) * coeff) * H - hmin * hmax * coeff * w)
        for i, v in enumerate((tr, rl, tp, ur, ul, ub, links)):
            total[i] += v
        parts[key] = [H, dd]
        goal += rate * (w - excluded)

    # The same support is marked across all 33 colours.
    for j, a in enumerate([h, D]):
        eq(parts[None][j], a)
        eq(sum(parts[key][j] for key in types), 32 * a)
        eq(sum(key[1] * parts[key][j] for key in types), (3 * k - k % 2) * a)
        eq(
            sum(key[2] * parts[key][j] for key in types),
            (comb(3 * k, 2) - 3 * k // 2) * a,
        )
    for x, y0 in zip(total, [3 * h, 3 * h, 9 * k * h, 3 * D, 3 * D, 9 * k * D, 9 * D]):
        eq(x, y0)
    return rows, goal * Fraction(33 * size * comb(11, k), comb(33, 3 * k))


def charge_bound(k, scale, data, prices):
    rows, R = price_problem(k, scale, data)
    conditions = rows.ineq + rows.eq
    for i, p in prices[k].items():
        assert 0 <= i < len(conditions)
        assert i >= len(rows.ineq) or p >= 0
        R -= conditions[i] * Fraction(p, 10**19)
    assert all(isinstance(a, (Fraction, int)) for a in R.coeff.values())
    names = ("mix", "w", "n", "p")
    assert all(
        v is None or v in ("H", "D") or isinstance(v, tuple) and v[0] in names
        for v in R.coeff
    )
    U = 528 - 9 * k * (33 - 3 * k) // 2
    # Bound every leftover coefficient from above after multiplying the rows.
    best = {
        t: max(
            [0]
            + [
                v
                for key, v in R.coeff.items()
                if isinstance(key, tuple) and key[0] == t
            ]
        )
        for t in names
    }
    residual = best["mix"] + 33 * (best["w"] + U * best["n"] + U * U * best["p"])
    return (
        R.coeff.get(None, 0) + residual,
        R.coeff.get("H", 0),
        max(0, R.coeff.get("D", 0)),
    )


def check(source, support):
    mode, *scale = map(int, next(source).split())
    assert mode == 1 and scale == [4968, 5880, 6639, 6732]
    planes = [list(map(int, next(source).split())) for _ in range(4)]
    assert [tuple(r[:3]) for r in planes] == [
        (2, 2, 7),
        (2, 3, 6),
        (2, 4, 5),
        (3, 4, 4),
    ]
    assert all(len(row) == 9 and min(row) >= 0 for row in planes)
    starts = [list(map(int, next(source).split())) for _ in range(353)]
    data, _ = co["read_marks"](source)
    prices = {k: {} for k in range(2, 6)}
    for line in (HERE / "path.prices").read_text().splitlines():
        k, i, v = map(int, line.split())
        assert i not in prices[k]
        prices[k][i] = v
    coeff = {k: charge_bound(k, scale, data, prices) for k in range(2, 6)}

    gaps = [[], []]
    for expected in range(176, 529):
        m, z, *nums = map(int, next(support).split())
        raw = nums.pop()
        assert m == expected and len(nums) == 20 and raw == 2 * z - sum(nums[::5])
        s = starts[m - 176]
        assert s[0] == m and len(s) == 11
        initial = Fraction(raw, 10**8) + co["three_pieces"](m, s[3:], planes)
        cost = [Fraction(0), Fraction(0)]
        for k in range(2, 6):
            a, b, d = coeff[k]
            _, n, f, u, p = nums[(k - 2) * 5 : (k - 1) * 5]
            q = 33 - 3 * k
            h = Fraction(f, n)
            assert h == co["mean"](m, 11 - k)
            cap = 528 - 9 * k * q // 2
            floorh = max(
                0, (cap - comb(3 * k, 2) + 2) // 3, cap - comb(3 * k, 2) - 528 + m
            )
            assert floorh <= h <= cap
            m2 = min(Fraction(u, n), h * (cap + floorh) - cap * floorh)
            assert m2 >= h * h
            D = (1 - Fraction(9, q)) * m2 + 2 * h + Fraction(p, n)
            for t in range(2):
                cost[t] += (a + b * h + d * D) * Fraction(
                    scale[k - 2], scale[k - 2] - 72 * t
                )
        for t in range(2):
            gaps[t].append((initial - cost[t], m))
    assert next(support, None) is None
    for t, target in enumerate((1318, 66)):
        gap, m = min(gaps[t])
        print("q =", t, "lower bound in parts per million", floor(gap * 10**6), "at", m)
        assert gap * 10**6 >= target


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with open(sys.argv[1]) as f:
        check(f, sys.stdin)
