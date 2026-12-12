"""Integer checks for FOUR-WORDS.md. No external solvers or graph search."""

from itertools import combinations, combinations_with_replacement, product
from math import comb

WEIGHTS = tuple(range(36, 61, 4))


def moments():
    assert 15*6 + 24*5 == 210 and 15*36 + 24*25 == 1140
    assert (40*9 - 5*140 + 6*59)//2 == 7
    costs = {i: (i-2)*(i-3)//2 for i in range(8)}
    for i in range(4, 8):
        choices = [p for p in combinations_with_replacement(range(8), 14-2*i)
                   if sum(p) == 40-8*i]
        if i >= 5:
            assert all(sum(costs[j] for j in p)+costs[i] > 7 for p in choices)
        else:
            assert min(sum(costs[j] for j in p if j < 2) for p in choices) == 4
    possible = {(x, y, h) for x, y in product(WEIGHTS[1:], repeat=2)
                for h in range(0, 11, 2) if x+y == 60+2*h}
    assert possible == {(40, 40, 10)}
    for h in range(0, 11, 2):
        assert 6*h != 2*(60-36+h)
    assert 24-16+1 == 9


def from_weights():
    rows = set()
    triples = list(combinations_with_replacement(WEIGHTS, 3))
    assert len(triples) == 84
    for s in triples:
        m = tuple(sum(s)//4 - x//2 for x in s)
        ell = 36-sum(m)
        if ell < 0 or min(m) < 8:
            continue
        for r in range(2*min(m)+1):
            e = tuple(2*x-r for x in m)
            d = 7*ell-sum(e)
            if d % 2 or not 0 <= 2*d <= ell**2:
                continue
            for x, y in zip(m, e):
                if y > x*ell or (3*x+y) % 2:
                    break
                if 3*x+3*y+max(0, y-x) > x*(x-1)-3*x-y:
                    break
                rem = 2*x*x-9*y-8*(sum(m)-x)+6*(sum(e)-y)-2*(3*x+y)
                if rem < 0 or ell*rem < y*y:
                    break
            else:
                rows.add((s, m, ell, e, d))
    return rows


def from_sizes():
    """Start from multiplicities. Minimize sums of squared degrees directly."""
    rows = set()
    tested = 0
    for abc in combinations_with_replacement(range(3, 31), 3):
        m = abc[::-1]
        ell = 36-sum(m)
        s = tuple(2*(sum(m)-x) for x in m)
        if ell < 0 or not set(s).issubset(WEIGHTS):
            continue
        for first in range(2*m[0]+1):
            e = tuple(first+2*(x-m[0]) for x in m)
            if min(e) < 0:
                continue
            tested += 1
            d = 7*ell-sum(e)
            if d not in range(0, 2*(ell*ell//4)+1, 2):
                continue
            for i, (x, y) in enumerate(zip(m, e)):
                total = 3*x+y
                if total % 2 or y > ell*x:
                    break
                lo, hi = divmod(total, x)
                paths = (x-hi)*comb(lo, 2)+hi*comb(lo+1, 2)
                if paths > 2*(comb(x, 2)-total//2):
                    break
                # Minimum from each class by direct balancing of degrees.
                lower = 2*total
                if ell:
                    q, k = divmod(y, ell)
                    lower += (ell-k)*q*q+k*(q+1)**2
                for j, (z, t) in enumerate(zip(m, e)):
                    q, k = divmod(t, z)
                    for h, count in ((q, z-k), (q+1, k)):
                        pair = (3+h)**2+h**2 if i == j else 2*(2-h)**2
                        lower += count*pair
                if lower > 2*x*x+12*x-total:
                    break
            else:
                rows.add((s, m, ell, e, d))
    return rows, tested


def grid():
    # In the size-three case form the six endpoints and three move centers.
    edges = {tuple(sorted((i, (i+1) % 6))) for i in range(6)}
    for center in range(3):
        for j in (center, center+3):
            for u in (j, (j+1) % 6):
                edges.add((u, center+6))
    g = [{y for y in range(9) if tuple(sorted((x, y))) in edges} for x in range(9)]
    assert all(len(neighbors) == 4 for neighbors in g)
    assert all(len(g[x] & g[y]) == 2-(y in g[x]) for x, y in combinations(range(9), 2))
    coordinates = [(1, 2), (1, 3), (2, 3), (2, 1), (3, 1), (3, 2),
                   (1, 1), (3, 3), (2, 2)]
    for i, j in combinations(range(9), 2):
        share = any(x == y for x, y in zip(coordinates[i], coordinates[j]))
        assert (j in g[i]) == share
    admissible = [g for g in range(2079//9+1)
                  if (9*g)**2-99*11*9*g <= 396*(2079-9*g)]
    assert max(admissible) <= 149
    assert 4*4158-18*149 == 13950
    return max(admissible)


def certificate():
    assert 252**2 == 54*(1032+144)
    assert 2*120*1032 - (252**2-144) == 184320
    columns = []
    for s in (0, *WEIGHTS[:-1]):
        u = 99-2*s
        h = (u*u-14*u-99)//2
        q = 11*(36-s//2)-144
        f = -7398+332*u+263*h+144*u*h+12*h*h
        rhs = 4*(184320*(s == 36)-2*max(0, q*q-144))
        if s:
            assert f <= rhs
        columns.append((u, h, f, rhs if s else None))
    assert [row[2] for row in columns] == [
        267863040, 715104, -7040, -73376, 0, -8096, -23936]
    lower = 2**11*(-7398+12*13950)-columns[0][2]
    upper = 4*1032*120**2
    assert (lower, upper) == (59821056, 59443200) and lower > upper
    return lower-upper


if __name__ == "__main__":
    moments()
    rows = from_weights()
    other, count = from_sizes()
    assert rows == other == {
        ((44, 48, 48), (13, 11, 11), 1, (5, 1, 1), 0),
        ((48, 48, 48), (12, 12, 12), 0, (0, 0, 0), 0),
    }
    assert 5*4+5+4 == 29 and 2*13-5 == 21
    print("84 weight triples,", count, "size and edge choices, two rows, one final pattern")
    print("Grid ceiling from the weaker crossing inequality", grid())
    print("Rank certificate gap", certificate())
