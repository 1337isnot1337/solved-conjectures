"""Exact arithmetic for the cost-one bound. See cost-one.md."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import sys
from math import ceil, comb, factorial, floor, prod
from pathlib import Path

Q = 100000
SCALE = 10**9
SIGMA = [0, 0, 4056, 5364, 5796, 6232]
SHIFT = [0, 0, 261, 177, 120, 0]
CASES = range(2, 6)


def mates(n):
    assert n >= 0 and n % 2 == 0
    return prod(range(n - 1, 0, -2))


def denominator(k, z, g):
    if z + 2 * g == 3 * k:
        return mates(3 * k + z) * mates(34 - 3 * k - z)
    x, y = 3 * k - z, 32 - 3 * k + z
    u = x - 2 * g
    return (comb(11, k) * (3 * k if z else 33 - 3 * k)
            * comb(x, 2 * g) * mates(2 * g)
            * prod(range(y, y - u, -1)) * mates(y - u))


def decode(t):
    r, b, l = t // 8, t % 4, (t // 4) % 2
    return r, b, l, 3 - r - b - 2 * l


def counts(nr, nb, ni, t, linked=0):
    r, b, l, f = decode(t)
    if r > nr or b > nb or l > ni or f < linked or l + f - linked > ni:
        return 0
    return (comb(nr, r) * comb(nb, b) * comb(ni, l)
            * comb(ni - l, f - linked) * 2**(f - linked))


def read_marks(stream):
    data = defaultdict(Counter)
    for row in stream:
        k, z, g, t, u, a, value = map(int, row.split())
        assert value > 0 and not data[k, z, g][t, u, a]
        data[k, z, g][t, u, a] = value
    prices = {}
    for row in Path(__file__).with_name('cost-one.prices').read_text().splitlines():
        k, z, g, *tokens = row.split()
        entries = Counter()
        for token in tokens:
            t, u, v = map(int, token.split(','))
            assert 0 <= t <= 12 and -3 <= u <= 12 and v >= 0
            entries[t, u] = v
        prices[int(k), int(z), int(g)] = entries
    assert prices.keys() == data.keys() == {
        (k, z, g) for k in CASES for z in (0, 1)
        for g in range((3 * k - z) // 2 + 1)
    }
    return data, prices


def witness(key, data, price, *, loss_limit=None):
    # Supplying a bound on 528 - m enables the refinements in two-exchange.md.
    refined = loss_limit is not None
    k, z, g = key
    y = 33 - 3 * k
    nr, nb = 1 - z, 3 * k - z - 2 * g
    ni = (y - nb - nr) // 2
    d, d2 = comb(y - 1, 2), comb(y - 4, 2)
    w = data[-1, -1, -1]
    base = F(w, 72 * denominator(k, z, g))
    mx = 3 * (y - 1) // 2
    types = [t for t in range(13) if counts(nr, nb, ni, t)]
    assert sum(counts(nr, nb, ni, t) for t in types) == comb(y, 3)
    forced = nr * ni
    cap, p, first = {}, {}, {}
    assert sum(data[t, -1, -1] for t in types) == w * (y // 3)
    for t in types:
        r, b, l, f = decode(t)
        n = counts(nr, nb, ni, t)
        cap[t] = n
        if r:
            cap[t] = min(cap[t], y - 1 if refined else mx - forced)
        if l:
            cap[t] = min(cap[t], (2 if refined else 3 - nr) * ni)
        if r and l:
            cap[t] = 0
        if b >= 2:
            cap[t] = min(cap[t], 3 * comb(nb, 2))
        if b == 3:
            cap[t] = min(cap[t], comb(nb, 2))
        s = F(d * data[t, -1, -1], w * n)
        p[t] = 1 / s if s > 1 else F(1)
        first[t] = floor(Q * p[t] * s)

    # An ordered pair has a fee at each endpoint and one residual.
    def fee(t, u, a):
        return (price[t, -3] + a * price[t, -2]
                + comb(a, 2) * price[t, -1] + price[t, u])

    residual = 0
    for t in types:
        r, b, l, f = decode(t)
        total = hits = 0
        for u in types:
            for a in range(4):
                n = (counts(nr, nb, ni, t) * comb(f, a)
                     * counts(nr - r, nb - b, ni - l - f, u, a))
                val = data[t, u, a]
                total += n
                hits += val
                if not n:
                    assert val == 0
                    continue
                score = p[t] * p[u] * F(2 * Q * d * d2 * val, w * n)
                residual = max(residual, ceil(score) - fee(t, u, a) - fee(u, t, a))
        assert total == counts(nr, nb, ni, t) * comb(y - 3, 3)
        assert hits == data[t, -1, -1] * (y // 3 - 1)

    def partner_limit(t, u):
        # Available triples of type u disjoint from a given triple of type t.
        if not refined:
            return cap[u]
        r, b, l, f = decode(t)
        root, cross, loop, _ = decode(u)
        limit = cap[u]
        if root:
            limit = min(limit, 0 if r else y - 4)
            if cross:
                limit = min(limit, 2 * (nb - b) // cross)
        if loop:
            limit = min(limit, 2 * (ni - l - f))
        if cross >= 2:
            limit = min(limit, 3 * comb(nb - b, 2) // comb(cross, 2))
        return limit

    fees = {t: sum(price[t, u] * partner_limit(t, u) for u in types) for t in types}
    degrees = 3 * (y - 17)
    if refined:
        degrees = max(degrees, 9 * (y - 17) - loss_limit - 6)
    partner_degree = 3 * (y - 4) // 2 if refined else mx - nr

    def bound(h):
        h -= forced
        if h < 0:
            return 0
        pair_limit = h * (h + 8) - (9 * h * h + y - 1) // y
        value = -residual * pair_limit
        costs = []
        for t in types:
            r, b, l, f = decode(t)
            number = h - degrees + 8
            if forced:
                number += forced if r else (l + f if refined else 3)
            penalty = (price[t, -3] * number
                       + price[t, -2] * f * partner_degree
                       + price[t, -1] * 3 * comb(f, 2)
                       + fees[t])
            costs.append((4 * d2 * first[t] - 2 * penalty, cap[t]))
        # Fill the cheapest types first.
        free = h
        for cost, limit in sorted(costs):
            take = min(limit, free)
            value += take * cost
            free -= take
        if free:  # No such family.
            return 0
        return floor(SCALE * base * max(0, value) / (4 * Q * d * d2))
    return bound


def h_range(k, m):
    s = 3 * k
    c = 528 - 3 * s * (33 - s) // 2
    return (max(0, (c - comb(s, 2) + 2) // 3, c - comb(s, 2) - 528 + m),
            min(c, m - (528 - c) // 3))


def aggregate(k, bounds, shift):
    # Optimise a linear price for g separately at each possible h.
    lo, hi = h_range(k, 176)[0], h_range(k, 528)[1]
    G = comb(3 * k, 2) - 3 * k // 2
    num = 3 * k - k % 2
    values = {}
    for h in range(lo, hi + 1):
        rows = []
        slopes = {0}
        for z in (0, 1):
            row = [bounds[k, z, g](h) - shift[z, g] if 2 * g + z < 3 * k else 0
                   for g in range((3 * k - z) // 2 + 1)]
            rows.append(row)
            for g, value in enumerate(row):
                for j in range(g):
                    slopes.add((value - row[j]) // (g - j))

        def subtotal(a):
            s0, s1 = [min(v - a * g for g, v in enumerate(row)) for row in rows]
            return (32 - num) * s0 + num * s1 + a * G

        values[h] = max(map(subtotal, slopes)) + bounds[k, k % 2, 3 * k // 2](h)
    return values


def mean(m, k):
    b = 3 * k // 2
    total = 0
    for u in [0, 1]:
        for i in [0, 1]:
            if u and k % 2 == 0:
                continue
            d = 3 - u - i
            count = 528 if u and i else 27 * m + 528 if not (u or i) else 3 * m - 528
            total += count * comb(16 - d, b - d)
    return F(total, 33 * comb(16, b))


def lower_hull(values, interval, mu):
    lo, hi = interval
    assert lo <= mu <= hi
    hull = []
    for x in range(lo, hi + 1):
        y = values[x]
        while len(hull) >= 2:
            a, b = hull[-2]
            c, d = hull[-1]
            if (d - b) * (x - c) < (y - d) * (c - a):
                break
            hull.pop()
        hull.append((x, y))
    for (a, b), (c, d) in zip(hull, hull[1:]):
        if a <= mu <= c:
            return b + (mu - a) * (d - b) / (c - a)
    assert lo == hi
    return F(values[lo])


def prevalence(parts):
    v = F(33 * factorial(11) * factorial(16), factorial(33))
    for k in parts:
        v *= F(factorial(3 * k), factorial(k) * factorial(3 * k // 2))
    for count in Counter(parts).values():
        v /= factorial(count)
    return v


def three_pieces(m, planes, rows):
    answer = F(0)
    for i, row in enumerate(rows):
        parts = row[:3]
        vals = []
        for j, price in enumerate((row[3:6], row[6:9])):
            penalty = sum(a * mean(m, k) for a, k in zip(price, parts))
            vals.append(F(planes[2 * i + j], 10**8) - penalty / Q)
        answer += prevalence(parts) * max(0, *vals)
    for parts in [(2, 2, 2, 5), (2, 2, 3, 4)]:
        answer -= prevalence(parts)
    answer -= 2 * prevalence((2, 2, 2, 2, 3))
    return answer


@lru_cache(None)
def path(length, initial):
    # Chosen edges excluding the first, adjacent chosen pairs, final bit.
    out = Counter({(0, 0, initial): 1})
    for _ in range(1, length):
        nxt = Counter()
        for (size, adj, last), n in out.items():
            nxt[size, adj, 0] += n
            nxt[size + 1, adj + last, 1] += n
        out = nxt
    return out


@lru_cache(None)
def circuit(length):
    out = Counter()
    for start in [0, 1]:
        for (size, adj, last), n in path(length, start).items():
            out[size + start, adj + last * start] += n
    return out


def splits(total, smallest=2):
    if total == 0:
        yield ()
        return
    for k in range(smallest, total + 1):
        for rest in splits(total - k, k):
            yield (k,) + rest


@lru_cache(None)
def rest(lengths):
    if not lengths:
        return Counter({(0, 0): 1})
    out = Counter()
    for (a, b), n in circuit(lengths[0]).items():
        for (c, d), m in rest(lengths[1:]).items():
            out[a + c, b + d] += n * m
    return out


def hist(k):
    size = 3 * k // 2
    for j in range(2, 18):
        for part in splits(17 - j):
            out = Counter()
            for (a, b, last), n in path(j, k % 2).items():
                for (c, d), m in rest(part).items():
                    if a + c == size:
                        out[last, b + d] += m*n
            assert sum(out.values()) == comb(16, size)
            yield out


def charge_table(k, data, bounds):
    # Remove a fixed amount from the charge in each signature. The residual
    # correction, averaged by aggregate(), may have either sign.
    costs, shift = {}, {}
    for z in (0, 1):
        for g in range((3 * k - z) // 2 + 1):
            key = k, z, g
            if 2 * g + z == 3 * k:
                costs[z, g] = 0
            else:
                shift[z, g] = bounds[key](SHIFT[k])
                costs[z, g] = (F(data[key][-1, -1, -1], 72 * denominator(*key))
                               - F(shift[z, g], SCALE))
    profiles = list(hist(k))
    assert len(profiles) == 176
    other = max(sum(costs[t] * v for t, v in row.items()) for row in profiles)
    key = k, k % 2, 3 * k // 2
    failed = F(data[key][-1, -1, -1], 72 * denominator(*key))
    initial = failed + other * F(32, comb(16, 3 * k // 2))
    return initial, aggregate(k, bounds, shift)


def loss(m, k, table):
    base, changes = table
    charge = base - lower_hull(changes, h_range(k, m), mean(m, 11 - k)) / SCALE
    assert charge >= 0
    cut = 33 * comb(16, 3 * k // 2) * comb(11, k)
    return charge * F(72 * cut, SIGMA[k] * comb(33, 3 * k))


def margin(start, losses, q):
    assert 72 * q < min(SIGMA[2:])
    return start - sum(u * F(SIGMA[k], SIGMA[k] - 72 * q)
                       for k, u in zip(CASES, losses))


@lru_cache(None)
def marked_path(length, initial, mark):
    # The last coordinate counts selected ends of the marked matching edge.
    out = Counter({(0, 0, initial, 0): 1})
    for edge in range(length - 1):
        nxt = Counter()
        for (size, adj, last, j), n in out.items():
            for bit in (0, 1):
                v = last + bit if edge == mark else j
                nxt[size + bit, adj + last * bit, bit, v] += n
        out = nxt
    return out


@lru_cache(None)
def marked_circuit(length):
    out = Counter()
    for flag in (0, 1):
        for (size, adj, last, j), n in marked_path(length, flag, 0).items():
            out[size + flag, adj + flag * last, j] += n
    return out


def singleton_bound(k, data):
    # Surcharge per singly labelled triple in units of 1e-9.
    charge = Counter()
    size = 3 * k // 2
    for z in (0, 1):
        for g in range((3 * k - z) // 2 + 1):
            key = k, z, g
            cross = 3 * k - z - 2 * g
            away = 16 - g - cross if z else g
            for typ, count in enumerate((away, cross)):
                v = data[key][-2, typ, -1]
                if v:
                    assert count and cross
                    num = SCALE * v
                    den = 840 * 72 * denominator(*key) * count
                    charge[z, g, 1 if typ else 2 - 2 * z] = (num + den - 1) // den
    best = [0, 0, 0]
    for r in range(2, 18):
        for part in splits(17 - r):
            if r > 2:
                for mark in range(r - 1):
                    group = 1 if mark == 0 else 2 if mark == r - 2 else 0
                    score = 0
                    for (x, g, z, j), v in marked_path(r, k % 2, mark).items():
                        for (y, h), w in rest(part).items():
                            if x + y == size:
                                score += v * w * charge[z, g + h, j]
                    best[group] = max(best[group], score)
            for length in set(part):
                others = list(part)
                others.remove(length)
                score = 0
                for (x, g, z), v in path(r, k % 2).items():
                    for (y, h, j), w in marked_circuit(length).items():
                        for (t, b), u in rest(tuple(others)).items():
                            if x + y + t == size:
                                score += v * w * u * charge[z, g + h + b, j]
                best[0] = max(best[0], score)
    total = 28 * best[0] + 2 * best[1] + 2 * best[2]
    return F(72 * total * comb(11, k), SCALE * SIGMA[k] * comb(33, 3 * k))


def eligible_cycles(results, data):
    rate = sum(singleton_bound(k, data) for k in CASES)
    assert rate * 10**9 <= 230171
    rate = F(230171, 10**9)
    gaps = []
    for m, start, losses in results:
        singles = (3 * m - 528) // 2

        def surplus(count, degree):
            mass = F(SIGMA[2], 72) * (start - sum(losses) - rate * count)
            return mass - degree * start

        limit = min(singles, max(181, 1556 - 4 * m))
        if limit >= max(0, 2 * m - 528):
            gaps.append((surplus(limit, 2), m))
        for threshold, core in [(328, 3), (317, 5), (284, 10), (184, 20)]:
            if m <= threshold:
                assert surplus(singles, 2 * (core - 1)) > 0
        for colours, core in [(6, 12), (7, 10), (8, 8), (9, 6), (10, 2)]:
            if m <= 176 + 16 * colours:
                count = min(singles, 16 * colours + comb(colours, 2))
                assert surplus(count, 2 * (core - 1)) > 0
    gap, at = min(gaps)
    print("Eligible graph surplus in ppm", floor(gap * 10**6), "at", at)
    assert len(gaps) == 179 and gap * 10**6 >= 48000


def main():
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    rows = [tuple(map(int, next(sys.stdin).split())) for _ in range(4)]
    assert [r[:3] for r in rows] == [(2, 2, 7), (2, 3, 6), (2, 4, 5), (3, 4, 4)]
    assert all(len(r) == 9 and min(r) >= 0 for r in rows)
    inputs = [tuple(map(int, next(sys.stdin).split())) for _ in range(353)]
    data, prices = read_marks(sys.stdin)
    bounds = {key: witness(key, val, prices[key]) for key, val in data.items()}
    tables = {k: charge_table(k, data, bounds) for k in CASES}
    results = []
    gaps = []
    for m, (x, raw, upper, *planes) in enumerate(inputs, 176):
        assert x == m and len(planes) == 8
        start = F(raw, 10**8) + three_pieces(m, planes, rows)
        losses = [loss(m, k, tables[k]) for k in CASES]
        results.append((m, start, losses))
        assert 0 <= upper <= 10**8
        # The isolated triple must have multiplicity one.
        singles = (3 * m - 528) // 2
        isolated = F(singles * upper, 496 * 10**8)
        gaps.append((F(SIGMA[2], 72) * (start - sum(losses)) - 2 * start - isolated, m))

    eligible_cycles(results, data)
    start_ppm = floor(min(v for _, v, _ in results) * 10**6)
    print("Starting bound in ppm", start_ppm)
    assert start_ppm >= 79442
    gap, at = min(gaps)
    print("Transfer graph surplus in ppm", floor(gap * 10**6), "at", at)
    assert gap * 10**6 >= 320000
    for q, target in [(0, 15430), (2, 13355), (4, 11135), (6, 8757),
                      (8, 6201), (10, 3446), (12, 468)]:
        best, arg = min((margin(s, l, q), m) for m, s, l in results)
        print("q", q, "weighted ppm", floor(best * 10**6), "at", arg)
        assert best * 10**6 >= target
    # These limitations concern the computed estimates only.
    _, s, l = results[-1]
    assert margin(s, l, 13) < 0
    assert F(SIGMA[2], 72) * (s - sum(l) - 528 * F(230171, 10**9)) < 2 * s
    _, s, l = results[0]
    assert margin(s, l, 42) * 10**6 >= 6640
    assert F(4056, 72) * (1 - sum(l) / s) > 39
    print("Steiner weighted ppm for q=42", floor(margin(s, l, 42) * 10**6))


if __name__ == '__main__':
    main()
