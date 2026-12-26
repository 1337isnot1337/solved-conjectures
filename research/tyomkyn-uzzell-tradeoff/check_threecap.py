"""Check the two singleton thresholds, contact table and three-part constructions."""

from itertools import combinations, product
from math import comb
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_triple.py")))
Graph, turan, exact_budget, split = (
    tools[key] for key in ("Graph", "turan", "exact_budget", "split")
)

# Bits 0 and 1 correspond to z_1 and z_2. In part 3, z_3 is always present.
TABLE = [
    ([0, 3], [3]),
    ([0, 1, 3], [2, 3]),
    ([0, 1, 2, 3], [1, 2]),
]


def contact_checks():
    best = [-10] * 5
    seen = []
    for flags in product(range(2), repeat=7):
        xs = [i for i in range(4) if flags[i]]
        ys = [i for i in range(1, 4) if flags[3 + i]]
        # For the upper bound, test absent contacts in part 3 alone.
        if any(not any(y & bit and not y & x for y in ys)
               for x in xs for bit in [1, 2] if not x & bit):
            continue
        value = sum(x.bit_count() for x in xs) + int(3 in ys)
        value -= sum(bool(x & y) for x, y in product(xs, ys))
        delta = 2 - value
        assert len(xs) + len(ys) - 1 - delta <= 2 + int(delta > 0)
        best[len(xs)] = max(best[len(xs)], value)
        if (xs, ys) in TABLE:
            # The construction also needs the reverse witnesses.
            assert all(any(x & bit and not x & y for x in xs)
                       for y in ys for bit in [1, 2] if not y & bit)
            assert value == 4 - len(xs)
            seen.append((xs, ys))
    assert len(seen) == 3 and best[2:] == [2, 1, 0]


def imbalance(total, x):
    return turan(total, 4) - x * (total - x) - turan(total - x, 3)


def cap_checks():
    count = 0
    for total in range(4, 161):
        z = total // 4
        for cap in range(z + 2):
            t = min(2, max(0, z - cap))
            charges = [k + imbalance(total, min(z, cap + k)) for k in range(z + 3)]
            assert min(charges) == max(0, z - cap)
            assert min(charges[:3]) == charges[t]
            count += 1
    return count


def test(n, m, a=3, b=4):
    total = n - 3
    budget = exact_budget(n, a, b)
    h, rho = split(n, m, budget)
    z = total // 4
    u = 3**m + 3 * m + comb(m, 2) + 1
    v = 3**m + m + 2
    t = min(2, max(0, z - v))
    cost = t + imbalance(total, min(z, v + t))
    return h, rho, t, cost, int(z <= u + rho) + int(cost <= rho)


def distribute(total, k):
    return [(total + i) // k for i in range(k)]


def graph(n, m, a=3, b=4):
    h, rho, t, cost, bonus = test(n, m, a, b)
    surplus = h - (3 * 3**m + m + comb(m, 2))
    assert surplus <= rho + m + 5
    if surplus > 0:
        assert bonus == 0
        loss = int(surplus > rho + 4 + int(rho > 0))
        h -= loss
        rho += loss * (m - 1)
        t = int(rho > 0)
    total = n - 3
    sizes = distribute(total, 4)
    if bonus == 2:
        size = min(total // 4, 3**m + m + 2 + t)
        sizes = distribute(total - size, 3)
        sizes.insert(2, size)
    parts = [range(3 + sum(sizes[:i]), 3 + sum(sizes[:i + 1])) for i in range(4)]
    g = Graph(n, 4)
    expected = set(range(3))
    deleted = set()
    rows = [dict(zip("uvbcd", [parts[0][s], parts[0][s + m],
                               *[p[s] for p in parts[1:]]], strict=True)) for s in range(m)]
    for s, row in enumerate(rows):
        expected.update(row.values())
        for z, v in product(range(3), row.values()):
            g.join(z, v)
        for x, y in ["ub", "vc"]:
            deleted.add(frozenset((row[x], row[y])))
        for t2, other in enumerate(rows):
            if s != t2:
                for letter in "uvbc":
                    deleted.add(frozenset((row["d"], other[letter])))

    used = [2 * m, m, m, m]

    def add(i, mask, word):
        v = parts[i][used[i]]
        used[i] += 1
        assert v not in expected
        expected.add(v)
        for z in range(3):
            if mask >> z & 1:
                g.join(v, z)
        for row, letters in zip(rows, word, strict=True):
            for letter in letters:
                deleted.add(frozenset((v, row[letter])))
        return v

    xs, ys = TABLE[t] if bonus == 2 or surplus > 0 else ([3], [])
    x_users = {x: add(2, x | 4, "d" * m) for x in xs}
    y_users = {y: add(3, y, "c" * m) for y in ys}
    for x, y in product(xs, ys):
        if x & y:
            deleted.add(frozenset((x_users[x], y_users[y])))

    extra = max(0, sizes[0] - 2 * m - 1 - 3**m - m) if bonus else comb(m, 2)
    if surplus > 0:
        add(1, 3, "d" * m)
        fourth = add(3, 4, "b" * m)
        extra += max(0, surplus - loss - 4 - 2 * t)
    options = [rowset for k in [1, 2, 3] for rowset in combinations(range(m), k)]
    assert m + extra <= len(options)
    for pattern in options[:m + extra]:
        add(0, 7, ["bc" if s in pattern else "d" for s in range(m)])

    counts = [0] * 3
    free = [0, 1, 2]
    if bonus:
        counts[0] = sizes[0] - used[0] - 1
        free.remove(0)
    if bonus == 2:
        counts[2] = sizes[2] - used[2] - 1
        free.remove(2)
    # When part 3 is uncapped, include its all-d user in the even split.
    left = h - (len(xs) - int(2 in free)) - len(ys) - m - extra - sum(counts)
    if surplus > 0:
        left -= 2  # One additional user in each of parts 2 and 4.
    for i, count in zip(free, distribute(left, len(free)), strict=True):
        counts[i] = count - int(i == 2)

    for i, alphabet in enumerate(["bcd", "ucd", "vbd"]):
        required, spare = [], []
        for w in product(alphabet, repeat=m):
            mask = 1 << i
            if set(w) == {"d"}:
                if i == 2:
                    continue
                mask = 7
            if i == 0:
                if "b" not in w:
                    mask |= 2
                if "c" not in w:
                    mask |= 4
            if i == 1 and "u" not in w:
                mask |= 1
            forced = mask.bit_count() > 1 or any(w.count(j) >= m - 1 for j in alphabet)
            (required if forced else spare).append((mask, w))
        assert len(required) <= counts[i] <= len(required) + len(spare), (n, i, counts)
        for mask, word in (required + spare)[:counts[i]]:
            vertex = add(i, mask, word)
            if surplus > 0 and i == 1 and mask == 7:
                deleted.add(frozenset((vertex, fourth)))
    for i, p in enumerate(parts):
        rest = p[used[i]:]
        if (i == 0 and bonus) or (i == 2 and bonus == 2):
            assert len(rest) == 1
            expected.add(rest[0])
        else:
            assert len(rest) >= 2

    for p, q in combinations(parts, 2):
        for x, y in product(p, q):
            if frozenset((x, y)) not in deleted:
                g.join(x, y)
    paid = cost if bonus == 2 else max(0, extra - comb(m, 2))
    if surplus > 0:
        paid += t
    assert paid <= rho and len(expected) == 3 + 5 * m + h + bonus
    assert g.deficit() == exact_budget(n, a, b) - rho + paid
    assert g.finish(0, expected) == g.deficit()
    return n * (n - 1) // 2 - turan(n, 4) + g.deficit()


def transitions():
    # At fixed m, maximize H minus the ordinary and one/two-row allowance,
    # counting all admissible contact profiles and charging the remaining
    # spare edges for three-row users. Take m large enough for the step.
    options = []
    for flags in product(range(2), repeat=13):
        second = [4 * i for i in range(2) if flags[i]]
        third = [i for i in range(4) if flags[2 + i]]
        fourth = [i for i in range(1, 8) if flags[5 + i]]
        if 0 in second and not any(y & 4 for y in fourth):
            continue
        if any(not any(y & bit and not y & x for y in fourth)
               for x in third for bit in [1, 2] if not x & bit):
            continue
        gain = sum(1 + x.bit_count() for x in second) + sum(x.bit_count() for x in third)
        gain += sum(y.bit_count() - 1 for y in fourth)
        gain -= sum(bool(x & y) for x, y in product(second + third, fourth))
        mixed = sum(y > 4 for y in fourth)
        slots = len(second) + len(third) + len(fourth) - 2
        options.append((slots, 4 - gain, mixed))
    for m in range(13, 23):
        for budget in range(2 * m - 2):
            best = max(slots + budget - cost - m * mixed
                       for slots, cost, mixed in options if cost + m * mixed <= budget)
            assert best == 4 + budget + int(budget > 0)
    return len(options)


if __name__ == "__main__":
    contact_checks()
    print("Capped optima", cap_checks())
    cases = [(n, 4) for n in (351, 355, 356, 359, 360, 363)] + [
        (573, 4, 3, 5), (1017, 5), (1091, 5),
    ]
    print("Graphs", len(cases), "nonedges", sum(graph(*case) for case in cases))
    assert test(573, 4, 3, 5)[0] == 253 and test(574, 4, 3, 5)[0] == 254
    assert test(1017, 5) == (652, 3, 2, 3, 2)
    assert test(1091, 5)[-1] == 1 and test(1092, 5)[-1] == 0
    print("Contact profiles", transitions())
    orders = [476, 477, 478, 479, 480, 481, 482, 485]
    assert [test(n, 4, 2, 3)[:2] for n in orders[:3]] == [(257, 0), (258, 0), (258, 2)]
    steps = [(n, 4, 2, 3) for n in orders] + [(1145, 5)]
    print("Step graphs", len(steps), "nonedges", sum(graph(*case) for case in steps))
