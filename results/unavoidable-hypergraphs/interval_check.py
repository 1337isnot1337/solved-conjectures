"""Exact tests of the adjacent interval and all inequalities on sampled orders."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import lcm
from random import Random


def check(q, lam, terms):
    pts = [1 << i for i in range(q+1)]
    V = sum(pts)

    def raw(S):
        return sum(a*max(0, (A & S).bit_count()-h) for A, h, a in terms)

    t1, t2, t3, t4, t5 = [lam/(q+1-i) for i in range(1, 6)]
    d = 2-lam
    T = max(t1, min(t2, t3-d/2))
    three = d/2 >= t3-t2
    s = t3-T if three else Q(0)
    assert t5-t3 > t3-t1 and t2+t4 >= 2*t3
    assert T == (t3-s if three else t2)
    assert s <= d/2 and s <= Q(4, q*(q-2))
    unit = lcm(3, *(x.denominator for x in (lam, T, s)))*raw(V)
    lam, T, s = [int(x*unit) for x in (lam, T, s)]
    scale, c = lam//raw(V), unit//3

    def inc(y, S):
        return scale*(raw(S | y)-raw(S))

    if any(inc(y, V-y) > unit for y in pts):
        return

    # Find the two ends directly. Coordinates in one class are interchangeable.
    h = 3 if three else 2
    classes = {}
    for x in pts:
        key = tuple(bool(x & A) for A, _, _ in terms)
        classes.setdefault(key, []).append(x)
    choices = [x for group in classes.values() for x in group[:h]]
    for Z in permutations(choices, h):
        if any(inc(y, Z[0]) > unit-s for y in Z[1:]):
            continue
        start = sum(Z)
        left = [x for x in pts if x not in Z]
        cost = {x: inc(x, start) for x in left}
        if max(cost.values()) > 2*c:
            continue

        def eligible(y, extra):
            return inc(y, Z[0]) <= T+extra and cost[y] <= T+s+extra

        E = [y for y in left if cost[y] <= T]
        pair = (E+[y for y in left if y not in E and eligible(y, 0)])[:2]
        if len(pair) != 2:
            continue
        w = next((y for y in E+left if y not in pair and eligible(y, s)), None)
        if w:
            break
    else:
        raise AssertionError((q, lam, terms))
    must = [x for x in left if cost[x] > T+c]
    L = lam-scale*raw(start)-(len(left)-len(E))*T
    assert 0 <= L <= (len(E)+2)*lam//q and len(must) <= 5
    if len(E) <= 3:
        Y = [w]+pair
        assert set(E) <= set(Y)
        rest = must+[x for x in left if x not in Y+must]
        trials = [rest[:5]] if must else [rest[:5], rest[5:10]]
        i, B = next((i, B) for i, B in enumerate(trials)
                    if all(inc(y, start+sum(B)) <= T+c for y in Y))
        mode = 'mandatory' if must else ('retry' if i else 'few')
    else:
        m = 0 if len(must) >= 4 else (1 if L <= 4*c else 2)
        other = [x for x in left if x not in E+must]
        F = (must+other+E)[:5-m]
        fixed = start+sum(F)
        left2 = [x for x in other+E if x not in F]

        def ok(A):
            return all(inc(y, fixed+sum(A)) <= 2*c+T*(y not in E)
                       for y in left2 if y not in A)

        if m == 1 and len(E) == 4:
            last = next((x for x in left2 if x not in E and ok([x])), None)
            if last is None:
                x = left2[0]
                last = next(y for y in left2 if y != x and
                            inc(y, fixed+x) > 2*c+T*(y not in E))
                assert last in E and ok([last])
            B = F+[last]
        else:
            B = F+list(next(A for A in combinations(left2, m) if ok(A)))
        C = [y for y in E if y not in B and inc(y, start+sum(B)) <= T+c]
        assert len(C) >= 3
        Y = next(Y for Y in combinations(C[:5], 3)
                 if all(inc(y, V-sum(Y)) <= 2*c for y in Y))
        P = next(P for P in combinations(Y, 2)
                 if all(inc(y, V-sum(P)) <= unit-s for y in P))
        Y = [y for y in Y if y not in P]+list(P)
        mode = 'four-witness' if len(E) == 4 and set(B) & set(E) else f'fill-{m}'

    X = [x for x in left if x not in B+Y]
    order = list(Z)+B+X+Y
    rates = ([0, s, 0] if three else [0, 0])+[c-s]+[0]*4
    rates += [c-T]+[0]*(len(X)-1)+[c-s, s, 0]
    assert min(rates) >= 0 and sum(rates) == unit-T and sorted(order) == pts
    # Check every interval, including prefixes with the same cumulative rate.
    prefixes = [(0, 0)]
    S = total = 0
    for y, rate in zip(order, rates, strict=True):
        total += rate
        for A, u in prefixes:
            assert inc(y, A)+total-u <= unit
        S |= y
        prefixes.append((S, total))
    return h, mode


def main():
    counts = Counter()
    rng = Random(1815)
    for q in (15, 16, 17, 20, 24, 36):
        V = (1 << (q+1))-1
        transition = [2/(1+Q(2, q-2)-Q(2, j)) for j in (q, q-1)]
        for lam in (Q(1), *transition, sum(transition)/2, Q(2)):
            families = [[(V, h, 1)] for h in (0, 1, 2, 3, 5, q//2)]
            families += [[((1 << (q-i))-1, h, 1)] for i in (1, 2) for h in (0, 1)]
            families += [[(3, 1, 1), (12, 1, 1)], [(7, 2, 1), (56, 2, 1)]]
            for _ in range(25):
                t = []
                for _ in range(rng.randint(2, 7)):
                    m = rng.choice((1, 2, 3, 5, q//2))
                    A = sum(1 << i for i in rng.sample(range(q+1), m))
                    t.append((A, m-1, rng.randint(1, 50)))
                families.append(t)
            for terms in families:
                key = check(q, lam, terms)
                if key:
                    counts[key] += 1

    for i, mode in ((12, 'four-witness'), (13, 'retry')):
        terms = [(1 << j, 0, 13) for j in range(3, i)]
        terms.append(((15 << 3)+(1 << i), 4, 190-13*(i-3)))
        key = check(15, Q(19, 10), terms)
        assert key == (3, mode)
        counts[key] += 1
    for values, mode in (([47]*4+[2], 'fill-0'), ([52, 34]+[13]*8, 'mandatory')):
        key = check(15, Q(19, 10), [(1 << j, 0, a) for j, a in enumerate(values, 3)])
        assert key == (3, mode)
        counts[key] += 1
    print("Orders", sum(counts.values()), dict(sorted(counts.items())))


if __name__ == "__main__":
    main()
