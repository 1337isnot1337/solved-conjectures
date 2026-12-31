"""Integer checks for three teams with four exceptional colours at orders 33 and 34."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import re
from runpy import run_path

core = run_path(str(Path(__file__).resolve().with_name("four_costs.py")))
(counts, matching, record, mark_data, failures, price, EDGES, UNIT, REGULAR) = (
    core[k] for k in ("counts", "matching", "record", "mark_data", "failures", "price",
                      "EDGES", "UNIT", "REGULAR"))

# The four exceptional root mates in A,B,B,C are a,c,d,f.
ANCHORS = (0, 2, 3, 5)
HOMES = (0, 1, 1, 2)
OPTIONS = ((1, 2, 2), (0, 1, 2), (0, 1, 2), (0, 0, 1))
PAIR = set(combinations(ANCHORS, 2))
DIAGS = tuple(d for d in product(range(6), repeat=3)
              if d != REGULAR and min(counts(0, d)) >= 0)
SHIFT = 500000


def dimensions():
    """The absolute diagonal totals of the four matchings are 5,10,5."""
    number = {d: i for i, d in enumerate(DIAGS)}
    for j, b in enumerate(DIAGS):
        for k in range(j, len(DIAGS)):
            u = DIAGS[k]
            for i, a in enumerate(DIAGS):
                c = (5 - b[1] - u[1] - a[2],
                     5 - b[2] - u[2] - a[0],
                     10 - b[0] - u[0] - a[1])
                if c in number:
                    yield i, j, k, number[c]


def patterns():
    # Each column specifies the four anchor mates and the mate of x.
    def refinements(column):
        yield column
        for i, j in combinations(range(4), 2):
            if column[i] == 7+HOMES[j] and column[j] == 7+HOMES[i]:
                extra = list(column)
                extra[i], extra[j] = ANCHORS[j], ANCHORS[i]
                yield tuple(extra)

    for assignment in product(*(sorted(set(permutations(x))) for x in OPTIONS)):
        columns = [tuple(6 if i == j else 7+assignment[i][j-(j > i)]
                         for i in range(4)) + (root,) for j, root in enumerate(ANCHORS)]
        for cols in product(*(refinements(col) for col in columns)):
            taken = [(x, y) for col in cols for x, y in zip(ANCHORS, col) if x < y < 6]
            if len(taken) != len(set(taken)):
                continue
            rest = PAIR - set(taken)
            for double in range(1 + ({(0, 5), (2, 3)} <= rest)):
                yield cols, rest, double


def regular(home, links):
    dest = (home, (home+2) % 3, (home+1) % 3)
    col = {m: 7+dest[(m//2-home) % 3] for m in ANCHORS}
    for a, b in links:
        assert col[a] == 7+b//2 and col[b] == 7+a//2
        col[a], col[b] = b, a
    return tuple(col.values()) + (7+home,)


def others(rest, double):
    # A regular colour in home i takes only the indicated types of anchor edges.
    for i, kinds in enumerate(({(2, 5), (3, 5)}, {(0, 5), (2, 3)}, {(0, 2), (0, 3)})):
        used = rest & kinds
        sets = [used] if i == 1 and double else [{p} for p in sorted(used)]
        for links in sets:
            yield regular(i, links)
        for _ in range(10 - (i == 1) - len(sets)):
            yield regular(i, ())


def home(col):
    return col[-1]//2 if col[-1] < 6 else col[-1]-7


@cache
def board(col, d):
    """Ten choices for each free letter, in the same order for all four placements."""
    m = matching(counts(home(col), d), dict(zip((*ANCHORS, 6), col)))
    if m is None:
        return None
    mate, (rows, _, cols), (a, _, c, h, _, f, x) = m
    assert len(rows) == len(cols) == 10
    return tuple(record(mate, (a, b, c, h, e, f, x)) for b in rows for e in cols)


@cache
def rename(p, split, flip):
    q = (0, 1, 2+flip, 3-flip, 5-split, 4+split, 6, 7, 8, 9)
    return tuple(q[p[q[j]]] for j in range(7))


@cache
def scores(edges, p, split, flip):
    marks = rename(p, split, flip)
    cost = failures(edges, marks)
    if cost is None:
        return -SHIFT, -SHIFT
    fee = price(marks)
    return cost[0]-fee, cost[1]-fee


def grid(col, d, split, flip):
    edges = counts(home(col), d)
    return [scores(edges, p, split, flip) for p in board(col, d)]


def bounds(pattern, split, flip):
    cols, rest, double = pattern
    c, h = (3, 2) if flip else (2, 3)
    n = 10*double + ((2, 3) in rest and not double) + len(rest - {(0, 5), (2, 3)})
    # Mate tests below refer to the original column indices.
    if split:
        u = ((0, c) in rest) + (cols[0][c-1] == 9) + (cols[c-1][0] == 9)
        v = ((h, 5) in rest) + (cols[3][h-1] == 7) + (cols[h-1][3] == 7)
        r, s = 10-v, 10-u
        return r, s, n-(10-min(r, s))*double
    # The first seed is fixed. The second closes at a free root at most
    # once per choice, or at x-h on an available AC pair in that colour.
    offset = 20 - ((h, 5) in rest) - ((0, h) in rest)
    col = cols[h-1]
    offset -= (col[0] == 9) + (col[3] == 7) + (col[0] == 5)
    return 10, 10, n+offset


@cache
def prefixes(col, d, split, flip):
    if board(col, d) is None:
        return None
    out = []
    for row in zip(*grid(col, d, split, flip)):
        total = [0]
        for x in sorted(row, reverse=True):
            # Invalid cells contribute zero after translation. None are in a clear set.
            assert x >= -SHIFT
            total.append(total[-1] + x)
        out.append(tuple(total))
    return out


@cache
def rates(col, split, flip, g, way):
    def take(d):
        line = prefixes(col, d, split, flip)
        return line[way][g] if line is not None else None
    return [take(d) for d in DIAGS]


@cache
def normal_bound(normal, split, flip, g, way):
    return 58730*g + sum(prefixes(col, REGULAR, split, flip)[way][g] for col in normal)


def screen(pattern, combos, normals, split, flip, threshold):
    """Retain only the cases needing a stronger test."""
    cols, _, _ = pattern
    r, c, h = bounds(pattern, split, flip)
    g = r*c-h
    if not split:
        # If a colour already closes the fixed seed, this placement is unavailable.
        fixed = {0, 2+flip, 5, 6}
        if any(all(x not in fixed or y in fixed for x, y in zip((*ANCHORS, 6), col))
               for col in cols):
            return combos
    if split:
        classes = {g: combos}
    else:
        classes = {}
        for entry in combos:
            q = g-counts(1, DIAGS[entry[1 if flip else 2]])[2]
            classes.setdefault(q, []).append(entry)
    keep = []
    for n, group in classes.items():
        assert 35 <= n <= 100
        for way in range(2):
            target = UNIT*n - threshold - normal_bound(normals, split, flip, n, way)
            a, b, d, e = [rates(col, split, flip, n, way) for col in cols]
            group = [(i, j, k, l) for i, j, k, l in group if a[i]+b[j]+d[k]+e[l] > target]
            if not group:
                break
        keep.extend(group)
    return keep


def three_teams(threshold):
    dims = list(dimensions())
    assert len(dims) == 76635
    total = Counter()
    assert len(DIAGS) == 125
    hard = []
    for t, pattern in enumerate(patterns(), 1):
        cols, pairs, double = pattern
        normals = tuple(sorted(others(pairs, double)))
        assert len(normals) == 29
        a, b, c, f = [rates(col, 1, 0, 50, 0) for col in cols]
        alive = [(i, j, k, l) for i, j, k, l in dims
                 if a[i] is not None and b[j] is not None and c[k] is not None
                 and f[l] is not None]
        total[0] += len(alive)
        for step, (s, y) in enumerate(product((1, 0), (0, 1)), 1):
            if not alive:
                break
            alive = screen(pattern, alive, normals, s, y, threshold)
            total[step] += len(alive)
        for comb in alive:
            hard.append((pattern, tuple(DIAGS[i] for i in comb)))
    assert t == 2316
    sizes = tuple(total[i] for i in range(5))
    assert sizes == (58758318, 2505689, 119821, 62626, 567)
    print("Three teams, models after each placement", *sizes)
    checked = Counter()
    for pattern, dims in hard:
        slack, k = fine(pattern, dims, threshold)
        assert slack <= -threshold
        if k:
            print("Extra vector", k, "margin", -slack, "diagonals", dims)
        checked[k] += 1
    assert checked == Counter({0: 563, 1: 1, 2: 1, 3: 1, 4: 1})
    print("Rectangle checks by price vector", *(checked[k] for k in range(5)))


EXTRA = (
    (0,)*15,
    (-500, 900, -700, -4500, 900, 900, 2000, -800, 900, 1500, 300, 1300, -11300, 24500, 16200),
    (1500, 900, 900, -800, 900, 900, 300, -4500, -700, -500, 2000, -24500, -8200, 71200, 59800),
    (800, -1100, -1000, -300, -1100, -1100, -400, -800, -1500, 800, -400, 10900, 0, -5700, -5700),
    (800, -1100, -1500, -800, -1100, -1100, -400, -300, -1000, 1800, 600, -3600, 6600, -2100, 3800),
)
FREE = tuple((i, j) for i, j in EDGES if i in (1, 4) or j in (1, 4))


@cache
def adjusted(p, special, vector):
    charged = sum(x for (i, j), x in zip(FREE, vector) if p[i] == j)
    if special:
        for m, i in ((1, 11), (4, 13)):
            j = p[m]
            assert j != 6
            t = j//2 if j < 6 else j-7
            if t != 2:
                charged += vector[i+t]
    return charged


@cache
def rectangle(M, r, s, h, double):
    # Select r rows and s columns, allowing h further removals.
    # If a matching has to be removed, use the smaller side.
    def using_rows(A, a, b):
        best = -SHIFT*100
        for pick in set(combinations(A, a)):
            for subset in set(combinations(tuple(zip(*pick)), b)):
                if double:
                    remain = [x for row in zip(*subset) for x in sorted(row)[1:]]
                    left = h-a
                else:
                    remain = [x for col in subset for x in col]
                    left = h
                assert left >= 0
                keep = sorted(remain)[left:]
                total = sum(keep)
                # Also evaluate the threshold expression in WildFourthGrid.
                z = keep[0]
                excess = sum(max(v-z, 0) for col in subset for v in col)
                low = sum(max(min(row)-z, 0) for row in zip(*subset)) if double else 0
                assert total == z*len(keep) + excess - low
                best = max(best, total)
        return best

    values = []
    if not double or r <= s:
        values.append(using_rows(M, r, s))
    if double and s <= r:
        values.append(using_rows(tuple(zip(*M)), s, r))
    return min(values)


@cache
def sharper(col, d, flip, r, s, h, double, way, vector):
    edges = counts(home(col), d)
    def entry(p):
        v = scores(edges, p, 1, flip)[way]
        if v == -SHIFT:
            return -SHIFT
        v -= adjusted(rename(p, 1, flip), d != REGULAR, vector)
        assert v > -SHIFT
        return v

    cells = tuple(map(entry, board(col, d)))
    return rectangle(tuple(cells[j:j+10] for j in range(0, 100, 10)), r, s, h, double)


def fine(pattern, dims, threshold):
    cols, pairs, double = pattern
    palette = Counter(zip(cols, dims))
    palette.update((col, REGULAR) for col in others(pairs, double))
    for k, vector in enumerate(EXTRA):
        add = 58730 + sum(vector) + vector[13]
        for flip in (0, 1):
            r, s, h = bounds(pattern, 1, flip)
            n = r*s-h
            for way in range(2):
                total = add*n + sum(m * sharper(col, d, flip, r, s, h, double, way, vector)
                                    for (col, d), m in palette.items())
                if total <= n*UNIT-threshold:
                    return total - UNIT*n, k
    raise AssertionError((pattern, dims))


def equal_price(p):
    total = 0
    for i, j in mark_data(p)[2]:
        if j == 6:
            if i//2 != 1:
                total -= 11650
        elif i//2 == j//2:
            if i//2 != 1:
                total -= 4469
        else:
            total += 20408 if i % 2 == j % 2 else -3634
    return total


def by_pair(home, j):
    d = (5-j, j if home == 0 else 0, j if home == 1 else 0)
    edges = counts(home, d)
    if home == 0:
        kinds = [(9, 9, 7), (8, 9, 7), (8, 8, 7), (3, 2, 7)]
    elif home == 1 and j:
        kinds = [(6, 9, 2), (6, 8, 2)]
    elif home == 1:
        kinds = [(8, 8, 8), (3, 2, 8)]
    else:
        kinds = [(7, 7, 9)]
    for c, h, root in kinds:
        state = matching(edges, {2: c, 3: h, 6: root})
        if state is None:
            continue
        mate, (left, _, right), label = state
        # Collapse repetitions of the same marked profile before looking up the counts.
        freq = Counter(record(mate, (a, b, label[2], label[3], e, f, 33))
                       for a, b in permutations(left, 2) for e, f in permutations(right, 2))
        assert sum(freq.values()) == 12100
        costs = []
        for p, n in freq.items():
            pair = failures(edges, p)
            if pair is not None:
                costs.extend([pair[0]-equal_price(p)]*n)
        both = int(c == 3)
        yield (home, j, both, 2*both+(c == 8)+(h == 8)), sorted(costs, reverse=True)


def two_teams():
    all_costs = dict(entry for i in range(3) for j in range(6 if i < 2 else 1)
                     for entry in by_pair(i, j))
    assert len(all_costs) == 31
    for g, expected in ((5631, 995751), (6431, 995250)):
        assert all(len(v) >= g for v in all_costs.values())
        cap = {p: -(-sum(v[:g])//g) for p, v in all_costs.items()}
        assert cap[1, 0, 1, 2] >= cap[1, 0, 0, 2]
        base = 45106 + 9*cap[0, 0, 0, 0] + 11*cap[2, 0, 0, 0]
        base += 8*cap[1, 0, 0, 2] + cap[1, 0, 1, 2]
        high = {(i, j): max(x for p, x in cap.items() if p[:2] == (i, j))
                for i in (0, 1) for j in range(1, 6)}
        worst = max(base+high[0, a]+high[0, b]+high[1, c]+high[1, d]
                    for a, b, c, d in product(range(1, 6), repeat=4)
                    if a+b == c+d and (a+b < 6) == (g == 5631))
        print("Two teams,", g, "markings, maximum", worst)
        assert worst == expected and (UNIT-worst)*g >= 120000


def read_prices():
    """Check the 21 edge prices and the five extra positions against Lean."""
    def single(i, j):
        x = [7]*7
        x[i], x[j] = j, i
        return tuple(x)

    source = Path(__file__).resolve().with_name("WildFourthPrices.lean").read_text()
    rows = [tuple(map(int, row.split(","))) for row in re.findall(
            r"^  \| (?:\d|_) => \[([-\d,\s]+)\]", source, re.M)]
    costs = [tuple(equal_price(single(i, j)) for i, j in EDGES)+(0,)*5]
    for vector in EXTRA:
        bonus = dict(zip(FREE, vector))
        item = tuple(price(single(*e))+bonus.get(e, 0) for e in EDGES)
        costs.append(item+vector[11:14]+vector[13:])
    assert rows == costs
    assert list(map(sum, rows)) == [45106, 58730, 114830, 229130, 46430, 57230]
    print("Six price lists agree")


def table():
    # Include even the boards bypassed by early exits in the joint check.
    special = set()
    normal = set()
    for cols, links, double in patterns():
        special.update(cols)
        normal.update(others(links, double))
    for col in sorted(special | normal):
        for d in DIAGS if col in special else (REGULAR,):
            for split, flip in product(range(2), repeat=2):
                prefixes(col, d, split, flip)
    core["check_table"]()


if __name__ == "__main__":
    read_prices()
    two_teams()
    three_teams(120000)
    table()
    answer = core["FILL"]*120000//(110592*UNIT)
    assert answer == 51849745920
    print("Distinct wins", answer)
