"""Exact cut counts with two prescribed transversal triples.

Run python3 -I -B team31.py. No external data or optimization packages.
The root is x, the first triple ace and the second bdf.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

UNIT = 10**6
MARKS = "abcdefx"
FILL = factorial(9)**3
BASE = 23408
PRICE = dict(ax=-12132, bx=-12132, ab=-4951, ce=21252, df=21252, cf=-4117, de=-4117)
RATE = 50000


def correction(edges):
    root = len(edges & {"ax", "bx"})
    cross = len(edges & {"ce", "df", "cf", "de"})
    return (6100*root*cross + 19976*(cross == 2)
            + 20810*("ab" in edges)*len(edges & {"cf", "de"}))


@cache
def polynomial(pairs):
    counts = {(0, 0, 0): 1}
    for i, j in pairs:
        nxt = dict(counts)
        for a, value in counts.items():
            b = list(a)
            b[i] += 1
            b[j] += 1
            b = tuple(b)
            nxt[b] = nxt.get(b, 0) + value
        counts = nxt
    return counts


@cache
def targets(reverse):
    rows = []
    for i, j, k in product(range(4), repeat=3):
        u = (2*i+k, 2*j+i, 2*k+j)
        if reverse:
            u = (u[0], u[2], u[1])
        ways = comb(3, i)*comb(3, j)*comb(3, k)
        for h in u:
            ways *= factorial(h)*factorial(9-h)
        if 1 <= i+j+k <= 5:
            rows.append((i+j+k, u, ways))
    return rows


@cache
def count(edges, external, pairs, reverse):
    """Count closed sides with at least one of the nine ordinary rows."""
    coefficients = polynomial(pairs)
    total = 0
    for first, second in product(range(2), repeat=2):
        h = first + second
        for root in range(2):
            inside = dict(zip(MARKS, [first, second]*3+[root]))
            if any(inside[a] != inside[b] for a, b in edges):
                continue
            forced = [0]*3
            for mark, team in external:
                forced[team] += inside[mark]
            # A closed side consisting only of seeds is excluded separately.
            assert not (h and not any(forced))
            for n, sizes, ways in targets(reverse):
                if n+h > 5 or root != (n+h) % 2:
                    continue
                need = tuple(s-f for s, f in zip(sizes, forced))
                total += ways*coefficients.get(need, 0)
    return total


def regular():
    tested = 0
    for k in range(4):
        for trial in combinations(PRICE, k):
            occupied = "".join(trial)
            if len(set(occupied)) < len(occupied):
                continue
            if ({"ax", "ce"} <= set(trial) or {"bx", "df"} <= set(trial)
                    or "x" not in occupied and len(occupied) == 6):
                continue
            e = frozenset(trial)
            remaining = dict(a=0, b=0, c=2, d=2, e=1, f=1, x=0)
            external = tuple((a, t) for a, t in remaining.items() if a not in occupied)
            pairs = ((0, 0),)*(3+len(e & {"ax", "bx", "ab"}))
            pairs += ((1, 2),)*(7+len(e & {"ce", "df", "cf", "de"}))
            amount = count(e, external, pairs, False)
            price = BASE + sum(PRICE[a] for a in e) + correction(e)
            assert amount*UNIT <= price*FILL
            tested += 1
    assert tested == 22
    print(tested, "regular profiles")

def template(r, t, u):
    """One exceptional matching with the first triple fixed.

    Team 0 contains the unmatched point. The second marked point
    goes to team t and the third goes to team u.
    """
    kinds = [(0, 0)]*(5-r) + [(1, 1)]*r + [(0, 2)]*(2*r) + [(1, 2)]*(11-2*r)
    team = [-1, 0]
    for pair in kinds:
        team.extend(pair)
    # Number partners consecutively, starting with (0,1) = (x,a).
    assert len(team) == 34
    c = next((i for i, a in enumerate(team) if (a, team[i ^ 1]) == (1, t)), None)
    if c is None:
        return None
    e = next((i for i, a in enumerate(team)
              if (a, team[i ^ 1]) == (2, u) and i ^ 1 != c), None)
    return None if e is None else (team, c, e)


def excess(r, t, u, reverse):
    case = template(r, t, u)
    if case is None:
        return None
    team, c, e = case
    choices = [[i for i in range(34) if team[i] == j and i not in (1, c, e)] for j in range(3)]
    assert all(len(v) == 10 for v in choices)
    profiles = Counter()
    for b, d, f in product(*choices):
        marks = dict(zip([1, b, c, d, e, f, 0], MARKS))
        edges = frozenset(a + marks[p ^ 1] for p, a in marks.items()
                          if p ^ 1 in marks and a < marks[p ^ 1])
        external = tuple((a, team[p ^ 1]) for p, a in marks.items() if p ^ 1 not in marks)
        pairs = tuple((team[i], team[i+1]) for i in range(0, 34, 2)
                      if i not in marks and i+1 not in marks)
        profiles[edges, external, pairs] += 1
    total = 0
    for (edges, external, pairs), n in profiles.items():
        assert "ax" in edges
        fee = 0
        for edge in edges - {"ax"}:
            if edge in {"bd", "ac", "ad", "bc", "ef", "ae", "ce"}:
                raise AssertionError(edge)
            if edge == "cd":
                fee += PRICE["ab"]
            elif edge in {"bf", "df"}:
                fee += PRICE["df"]
            else:
                assert edge in {"be", "de", "cf"}
                fee += PRICE["de"]
        scaled = UNIT*count(edges, external, pairs, reverse)
        total += n*max(0, scaled - (RATE + fee)*FILL)
    return total


def exceptional():
    amounts = [v for args in product(range(6), (1, 2), (0, 1), (False, True))
               if (v := excess(*args)) is not None]
    worst = max(amounts)
    assert worst <= 1000*9900*FILL
    print(len(amounts), "exceptional profiles,", -(-worst // (1000*FILL)), "ppm excess")


def total():
    ordinary = (31*BASE + 6*(PRICE["ce"]+PRICE["de"])
                + 4*PRICE["ax"] + 3*PRICE["ab"])
    collisions = 100*(3*(2*19976+2*20810) + 4*3*6100)
    margin = UNIT - ordinary - 2*RATE
    toll = collisions + 2*1000*9900
    assert (ordinary, collisions) == (765077, 31791600)
    assert margin*643 - toll >= 1000*35000
    assert (margin-54000)*643 >= toll
    assert 99*54000 > 5*UNIT
    assert FILL % (2**9*factorial(3)**3) == 0
    actual = FILL // (2**9*factorial(3)**3)
    print(actual, "partitions per seed pair")
    # Sum over good second seeds before converting from parts per million.
    per_first = 35 * actual
    assert 8*per_first == 120982740480000
    assert (margin*643 - toll)*FILL >= UNIT*per_first*2**9*factorial(3)**3
    print(8*per_first, "winning partitions guaranteed")



def sample():
    from pathlib import Path
    from runpy import run_path

    check = run_path(str(Path(__file__).resolve().with_name("circle_switches.py")))
    M = []
    for j, i in product(range(3), range(11)):
        row = [None]*34
        t, u = (j+1) % 3, (j+2) % 3
        for x in range(11):
            a = 11*j+x
            if x == i:
                row[33], row[a] = a, 33
            else:
                row[a] = 11*j+(2*i-x) % 11
            b = 11*t+x
            c = 11*u+pow(x+i+(j == 1), (3, 7, 9)[j], 11)
            row[b], row[c] = c, b
        M.append(row)
    check["proper"](M)
    side = {32, 1, 10, 30, 13, 11, 22, 7, 4, 29, 17, 18, 24, 5, 6, 27, 14, 21}
    for i in side:
        assert M[0][i] in side and M[12][i] in side
        M[0][i], M[12][i] = M[12][i], M[0][i]
    colour = check["proper"](M)

    def regular_at_root(m):
        h = m[33] // 11
        return all(m[i] == 33 or (i//11 + m[i]//11 - 2*h) % 3 == 0 for i in range(33))

    assert [c for c in range(33) if not regular_at_root(M[c])] == [0, 12]
    small = set()
    for seed in combinations(range(34), 3):
        S = check["closure"](colour, M, seed)
        if len(S) <= 12:
            small.add(frozenset(S))
    assert small == {frozenset(range(22, 34))}
    witnesses = [(0, 2, 6), (0, 3, 6), (0, 4, 3), (0, 4, 5)]
    for root in range(34):
        assert any(3 <= check["fixed_points"](M, root, *v) < 33 for v in witnesses)
    for f, g in combinations(M, 2):
        seen = set()
        sizes = []
        for v in range(34):
            if v in seen:
                continue
            start = len(seen)
            while v not in seen:
                seen.update([v, f[v]])
                v = g[f[v]]
            sizes.append(len(seen)-start)
        assert sorted(sizes) != [4, 6, 6, 6, 6, 6]

    def fails(P):
        return [c for c, m in enumerate(M) if not check["success"](P, m)]

    start = [ord(x)-ord("a") for x in "adidkccbeedcajgbfgefhhhijkbifagkjl"]
    assert sorted(start) == [i//3 for i in range(34)]
    middle = check["swap"](start, 13, 1)
    assert fails(start) == [1] and fails(middle) == [20]
    assert {v for v in range(34) if middle[v] == 0} == {0, 12, 29}
    assert {v for v in range(34) if middle[v] == 1} == {7, 15, 26}
    available = [v for v in range(33) if middle[v] >= 2]
    good = []
    for x, y in combinations(available, 2):
        if x//11 != y//11 or middle[x] == middle[y]:
            continue
        if len({13, 1, x, y}) < 4 or {middle[x], middle[y]} == {middle[13], middle[1]}:
            continue
        if not fails(check["swap"](middle, x, y)):
            good.append((x, y))
    assert (16, 17) in good and (14, 21) in good and (23, 28) in good
    print("Example checked,", len(good), "winning second moves under the stated restrictions")


if __name__ == "__main__":
    regular()
    exceptional()
    total()
    sample()
