"""Reproduce the bounds with three or six exceptions for orders 33 and 34.

Run python3 -IB team30.py. The adjacent team31.py provides the
closed-side coefficient extraction and the regular price check.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, perm, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

prior = run_path(str(Path(__file__).resolve().with_name("team31.py")))
FILL, UNIT, count = (prior[key] for key in ("FILL", "UNIT", "count"))
TEAMS = range(3)
FIRST = "ace"
TEAM = dict(zip("abcdef", (0, 0, 1, 1, 2, 2)))
KINDS = tuple((i, j) for i in TEAMS for j in TEAMS if i <= j)


def fee(edges):
    total = 0
    for a, b in edges:
        if b == "x":
            total -= 12132
        elif TEAM[a] == TEAM[b]:
            total -= 4951
        elif (a in FIRST) == (b in FIRST):
            total += 21252
        else:
            total -= 4117
    return total


def components(u, v):
    """Three components named by the root and the first and second seed."""
    def multinomial(t):
        return factorial(sum(t)) // prod(factorial(x) for x in t)

    total = 0
    for i, j, k in product(range(3), repeat=3):
        if i+j+k != 3:
            continue
        a = (i, j, k)
        b = tuple(2-x for x in a)
        rows = multinomial(a)*multinomial(b)*6
        labels = multinomial(a)*multinomial((4-i, 3+u-j, 3+v-k))
        total += rows*labels*prod(factorial(2*x+1)*factorial(4-x)**2 for x in a)
    return total


def by_connectivity(edges):
    """Independently count matchings on the slots with exactly these marked edges."""
    bits = {m: (1 if m in FIRST else 2) for m in "abcdef"}
    bits["x"] = 4
    free = set(bits) - set("".join(edges))

    @cache
    def all_ways(i, j, k, marks):
        if any(bool(marks & bits[x]) != bool(marks & bits[y]) for x, y in edges):
            return 0
        a, b, c = 2*i+k, 2*j+i, 2*k+j
        u, v, w = (sum(1 for x in free if x in t and marks & bits[x])
                   for t in ("abx", "cd", "ef"))
        # Each free mark is paired to an unmarked slot. Remaining
        # home slots pair among themselves and the cross slots biject.
        if a < u or (a-u) % 2 or b < w or c < v or b-w != c-v:
            return 0
        return (perm(a, u)*prod(range(1, a-u, 2)) *
                perm(b, w)*perm(c, v)*factorial(b-w))

    @cache
    def connected(i, j, k, marks):
        total = all_ways(i, j, k, marks)
        if total == 0:
            return 0
        # Subtract the possibilities for the component containing the root.
        for x, y, z, t in product(range(i+1), range(j+1), range(k+1), range(4, 8)):
            if t & marks != t or (x, y, z, t) == (i, j, k, marks):
                continue
            total -= (comb(i, x)*comb(j, y)*comb(k, z)*connected(x, y, z, t) *
                      all_ways(i-x, j-y, k-z, marks-t))
        return total

    all_count = all_ways(3, 3, 3, 7)
    assert all_count > 0 and FILL % all_count == 0
    return FILL - connected(3, 3, 3, 7)*(FILL//all_count)


def corrected():
    prices = prior["PRICE"]
    t = (components(0, 0), components(1, 0), components(0, 1), components(1, 1))
    assert t == (11546620968960, 31693950812160, 31693950812160, 95081852436480)
    n = 0
    for length in range(4):
        for e in combinations(prices, length):
            marks = "".join(e)
            if len(marks) != len(set(marks)):
                continue
            edges = frozenset(e)
            if ({"ax", "ce"} <= edges or {"bx", "df"} <= edges
                    or ("x" not in marks and len(marks) == 6)):
                continue
            extra = 0 if edges - {"ce", "df"} else 2*components("ce" in e, "df" in e)
            waiting = tuple((x, j) for x, j in zip("abcdefx", (0, 0, 2, 2, 1, 1, 0))
                            if x not in marks)
            h = len(edges & {"ab", "ax", "bx"})
            v = len(edges) - h
            unmarked = ((0, 0),)*(3+h) + ((1, 2),)*(7+v)
            loss = count(edges, waiting, unmarked, False) - extra
            assert loss == by_connectivity(edges)
            different = len(edges & {"cf", "de"})
            credit = 483*(1-h-different) + 844*(v-different)
            old = prior["BASE"] + fee(e) + prior["correction"](edges)
            assert loss*UNIT <= (old-credit)*FILL
            n += 1
    assert n == 22
    print("Connected-count check on all 22 regular profiles")


def pairs(d):
    r, s, t = d
    return (r, 5-r-s+t, 5-r-t+s, s, 6+r-s-t, t)


def remove(v, i):
    return v[:i]+(v[i]-1,)+v[i+1:]


def expose(state, name):
    """Place a new marked vertex in one matching, with multiplicity."""
    edges, leaves, v = state
    home = TEAM[name]
    for j, (other, team) in enumerate(leaves):
        if home == team:
            e = "".join(sorted((name, other)))
            yield 1, (tuple(sorted((*edges, e))), leaves[:j]+leaves[j+1:], v)
    for j, (a, b) in enumerate(KINDS):
        if v[j] and home in (a, b):
            n = v[j]*(2 if a == b else 1)
            yield n, (edges, leaves+((name, a+b-home),), remove(v, j))


def placements(state, names):
    if not names:
        yield 1, state
        return
    for u, new in expose(state, names[0]):
        for w, last in placements(new, names[1:]):
            yield u*w, last


@cache
def price(edges, leaves, v):
    # Called only for markings that do not already close a seed side.
    kinds = tuple(edge for edge, n in zip(KINDS, v) for _ in range(n))
    return UNIT*count(edges, leaves, kinds, False) - fee(edges)*FILL


def worst(state, names, g):
    """Round up the top g mean, allowing the worst choice of the good tuples."""
    costs = Counter()
    total = 0
    for n, (edges, leaves, v) in placements(state, names):
        total += n
        if ("ax" in edges and "ce" in edges or "bx" in edges and "df" in edges
                or not any(name != "x" for name, _ in leaves)):
            continue
        costs[price(edges, tuple(sorted(leaves)), v)] += n
    assert total == 1000
    left, amount = g, 0
    for p, n in sorted(costs.items(), reverse=True):
        used = min(left, n)
        left -= used
        amount += used*p
    assert left == 0
    return -(-amount // (g*FILL))


def fixed_first(d, anchor):
    """No ordinary edge of this matching lies inside the first seed."""
    if anchor:
        start = (("ax",), (), pairs(d))
        names = "ce"
    else:
        start = ((), (("x", 0),), pairs(d))
        names = "ace"
    for _, state in placements(start, names):
        edges, leaves, _ = state
        if edges == start[0]:
            key = tuple(dict(leaves)[c] for c in names)
            yield key, worst(state, "bdf", 669)


def split(d):
    """The two fixed non-home marks are paired with one another."""
    v = remove(pairs(d), 4)
    if min(v) < 0:
        return None
    return tuple(worst((("ax", edge), (), v), free, 670)
                 for edge, free in (("df", "bce"), ("cf", "bde"), ("de", "bcf")))


def reverse(d):
    r, s, t = d
    return r, t, s


def reflect(mark):
    # Interchange the non-home teams and the corresponding names.
    return tuple(-j % 3 for j in (*mark[:-2], mark[-1], mark[-2]))


def dimensions(all_d):
    for a, b in product(all_d, repeat=2):
        # Diagonal counts in the three local cyclic orders ABC, BCA, CAB.
        c = 5-a[2]-b[1], 5-a[0]-b[2], 5-a[1]-b[0]
        if c in all_d:
            yield a, b, c


def marks():
    # At each fixed vertex list the partner teams in colours A,B,C.
    # The two roots are already paired, so the -1 is unused.
    for a, c, e in product(permutations((1, 2)), permutations((0, 2)), permutations(TEAMS)):
        col = ((-1, *a), (c[0], -1, c[1]), e)
        yield ((col[1][0], col[2][0]),
               ((col[2][1]-1) % 3, (col[0][1]-1) % 3),
               tuple((col[j][2]-2) % 3 for j in (2, 0, 1)))


def evaluate(all_d, same, apart):
    two = [(5-j, j, 0) for j in range(6)]
    x = max(v for d in two for m, v in same[d].items() if len(m) == 2)
    y = max(v for d in two for m, v in same[reverse(d)].items() if len(m) == 2)
    z = max(v for d in two for mark, v in same[d].items() if len(mark) == 3)
    assert (x, y, z) == (76776, 76776, 59213)
    assert x+y+z <= 233482
    print("Two homes, upper bounds", x, y, z)

    W = tuple(marks())
    assert len(set(W)) == 24
    clean, blocked, sums = Counter(), Counter(), Counter()
    for dims in dimensions(all_d):
        for pattern in W:
            if any(m not in same[d] for d, m in zip(dims, pattern)):
                continue
            p = sum(same[d][m] for d, m in zip(dims, pattern))
            q = sum(same[reverse(d)][reflect(m)] for d, m in zip(dims, pattern))
            clean[min(p, q)] += 1
        if all(d in apart for d in dims):
            choices = []
            for j in TEAMS:
                # Colour j has the singleton among the three fixed marks.
                u, v, w = (dims[(j+k) % 3] for k in TEAMS)
                choices.append(apart[u][0]+apart[v][1]+apart[w][2])
                choices.append(apart[reverse(u)][0]+apart[reverse(v)][2]+apart[reverse(w)][1])
            blocked[min(choices)] += 1
            sums[sum(min(choices[i:i+2]) for i in (0, 2, 4))] += 1
    print("Common seed", sum(clean.values()), "models, maximum", max(clean))
    print("Split seeds", sum(blocked.values()), "models, maximum", max(blocked))
    print("Sum over all three singleton teams", max(sums))
    assert (sum(sums.values()), max(sums)) == (4023, 747906)
    assert (sum(clean.values()), max(clean)) == (56827, 233482)
    assert (sum(blocked.values()), max(blocked)) == (4023, 249302)


def six(same):
    """The AA count links the five first-team costs to the last cost."""
    x, y, z = [], [], []
    for j in range(6):
        d = (5-j, j, 0)
        x.append(max(v for m, v in same[d].items() if len(m) == 2))
        y.append(max(v for m, v in same[reverse(d)].items() if len(m) == 2))
        z.append(max(v for m, v in same[d].items() if len(m) == 3))
        assert x[j] <= 41319+23000*j
        assert y[j]+23000*j <= 158749
        assert z[j] <= 26105+23000*j
    assert x == [25348, 64319, 76776, 67312, 54379, 42454]
    assert y == [25348, 43165, 63217, 76776, 65889, 43749]
    assert z == [24366, 49105, 59213, 55989, 43729, 28011]
    totals = [x[p[0]]+y[sum(p)]+sum(z[j] for j in p[1:])
              for p in product(range(6), repeat=5) if sum(p) <= 5]
    assert len(totals) == 252 and max(totals) == 304488 == 41319+158749+4*26105
    print("Five plus one, maximum over 252 lists", max(totals))


def conclusion():
    base = 30*23408 + 6*(21252-4117-12132) - 3*4951
    assert base == 717405
    together = 100*(3*(2*19976+2*20810)+4*3*6100)
    separate = 100*(3*19976+4*20810+7*6100)
    assert (together, separate) == (31791600, 18586800)
    saving = 483*(30-4-3-6) + 844*3
    saving_split = 483*(30-3-3-4) + 844*4
    assert (saving, saving_split) == (10743, 13036)
    first = (UNIT - base + saving - 233482)*669 - together
    second = (3*(UNIT - base + saving_split) - 747906)*670 - 3*separate
    assert (first, second) == (8252064, 37360890)
    amount = FILL // (2**9 * 6**3)
    assert amount == 432081216000
    for w in (5*first, second):
        assert w*amount >= 16000000000000*UNIT
        print("Guaranteed partitions", w*amount//UNIT)

    saving_six = 483*(27-4-3-6) + 844*3
    net = base-3*23408-saving_six
    per_seed = (UNIT-net-304488)*669-together
    assert (saving_six, net, per_seed) == (9294, 637887, 6759525)
    assert 20*per_seed*amount >= 58000000000000*UNIT
    print("Five plus one, guaranteed partitions", 20*per_seed*amount//UNIT)


def compare_lean(all_d, same, apart):
    """Independently regenerate the 126 rows used by the Lean joint check."""
    path = Path(__file__).resolve().with_name("WildThirdData.lean")
    rows = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if " => 0x" in line:
            _, code, _, digits = line.split()
            assert int(code) not in rows
            rows[int(code)] = int(digits, 16)
    assert len(rows) == 126
    for d in all_d:
        r, s, t = d
        entries = [same[d].get(m, 0) for length in (2, 3)
                   for m in product(TEAMS, repeat=length)]
        entries.extend(apart.get(d, (0, 0, 0)))
        assert len(entries) == 39 and all(0 <= v < 2**18 for v in entries)
        word = sum(v << (18*k) for k, v in enumerate(entries))
        assert rows[36*r+6*s+t] == word
    print("All 126 Lean rows agree")


def main():
    prior["regular"]()
    corrected()
    all_d = tuple(d for d in product(range(6), repeat=3) if min(pairs(d)) >= 0)
    assert len(all_d) == 126
    same = {d: dict(pair for anchor in (True, False)
                    for pair in fixed_first(d, anchor)) for d in all_d}
    apart = {d: row for d in all_d if (row := split(d)) is not None}
    assert (sum(map(len, same.values())), 3*len(apart)) == (2786, 333)
    print("Individual markings", sum(map(len, same.values())), 3*len(apart))
    compare_lean(all_d, same, apart)
    evaluate(all_d, same, apart)
    six(same)
    conclusion()


if __name__ == "__main__":
    main()
