"""Verify the six-draw three-colour certificate with integers. Python 3.10+."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations
import json
from math import lcm
from pathlib import Path


B = F(1, 25)
UPPER = F(3197, 10000)
VERTICES = tuple(range(6))
COLOURS = tuple(range(3))
EDGES = tuple((i, j) for j in VERTICES for i in range(j))
BIT = {(u, v): 1 << t for t, (i, j) in enumerate(EDGES)
       for u, v in ((i, j), (j, i))}
PERMS = list(permutations(VERTICES))
RELABEL = list(permutations(COLOURS))
DATA = Path(__file__).with_name("trip-research.json")


def orbits():
    # Start with consecutive classes in nonincreasing order of size.
    for c in combinations_with_replacement(COLOURS, 6):
        if not c.count(0) >= c.count(1) >= c.count(2):
            continue
        allowed = [BIT[i, j] for i, j in EDGES if c[i] != c[j]]
        triangles = [BIT[i, j] | BIT[i, k] | BIT[j, k]
                     for i, j, k in combinations(VERTICES, 3)
                     if len({c[i], c[j], c[k]}) == 3]
        seen = set()
        for mask in range(1 << len(allowed)):
            g = sum(b for i, b in enumerate(allowed) if mask >> i & 1)
            if g in seen or any(g & t == t for t in triangles):
                continue
            edges = [e for e in EDGES if g & BIT[e]]
            orbit = set()
            for p in PERMS:
                image = sum(BIT[p[i], p[j]] for i, j in edges)
                for q in RELABEL:
                    d = [0] * 6
                    for i in VERTICES:
                        d[p[i]] = q[c[i]]
                    colours = tuple(d)
                    if colours == c:
                        seen.add(image)
                    orbit.add((image, colours))
            yield orbit


def root(g, c, r):
    return (g % (1 << (r*(r-1)//2))) * 3**r + sum(c[i]*3**i for i in range(r))


def flag(g, c, r, free):
    def code(p):
        n = 0
        for i in range(r):
            for j in p:
                n = 2*n + bool(g & BIT[i, j])
        for i, j in combinations(p, 2):
            n = 2*n + bool(g & BIT[i, j])
        for j in p:
            n = 3*n + c[j]
        return n
    return min(map(code, permutations(free)))


def moment_coefficients(data):
    # H, J, V, Q in the switching note
    h = j = v = q = F(0)
    for i, k, w in data['fourth']:
        y, s = F(i, 10), F(k, 50)
        assert 0 <= y <= 1 and s > 0 and w >= 0
        t = 2*s*(1 + y + y*y)/(3*(1 + y))
        h += w*(1 + y**3)
        j += w*2*(1 - y**3)/t**2
        v -= w*3/(2*s)
        q += w/(2*s**3)
    return h, j, v, q


def scorer(data):
    h, j, v, q = moment_coefficients(data)
    a = data['second']
    assert a >= 0
    # Integral common scaling for all coefficients, including H and J.
    unit = lcm(UPPER.denominator, 2, *(x.denominator for x in (h,j,v,q))) * 1250

    def scaled(x):
        y = F(x) * unit
        assert y.denominator == 1
        return y.numerator

    # (1) times the edge indicator on draws 4,5 and (2) without extra factors.
    # Use J = E[L]/2 - B E[E01] + 3 B^2.
    second = tuple(map(scaled, (a*6*B**2, -a*2*B, a, -a*B/2, F(a, 2), -a)))
    fourth = tuple(map(scaled, (-3*B*h+3*B**2*j, h/2-B*j, j/2, v, q)))

    cuts = defaultdict(list)
    for key, plus, zeros, w in data['cuts']:
        assert w >= 0
        def sign(t):
            if t in zeros:
                return 0
            return 1 if t in plus else -1
        cuts[key].append((w, {i: sign(i) for i in range(48)}))
    matrices = defaultdict(list)
    for tag, r, key, types, rows in data['squares']:
        k = (6-r)//2 if tag == '1' else (4-r)//2 if tag.startswith(('density','pair')) else 2
        if tag == '1':
            assert r in (0,2,4)
        elif tag in ('density','pair0','pair1','pair2'):
            assert r in (0,2)
        else:
            assert r == 1 and tag in ('max','min','class')
        assert len(types) == len(set(types)) and all(len(row)==len(types) for row in rows)
        columns = dict(zip(types, zip(*rows)))
        entries = {(i, j): sum(x*y for x, y in zip(u, z))
                   for i, u in columns.items() for j, z in columns.items()}
        matrices[r,key].append((k, tag, entries))
    m = scaled(2*B)
    weights = {'1':unit, 'density':scaled(UPPER), 'max':unit//2,
               'min':-2*m, 'class':unit//2, 'pair0':-m, 'pair1':-m, 'pair2':-m}
    def score(g, c):
        e = g & 1
        d = bool(g & BIT[4,5])
        same = c[0] == c[2] and c[1] == c[3]
        link = e * same * bool(g & BIT[2,3])
        two = e * bool(g & BIT[0,2]) * (2*(c[1]==c[2])-1)
        four = two * bool(g & BIT[0,3]) * bool(g & BIT[0,4]) * (2*(c[3]==c[4])-1)
        t = (fourth[0] + fourth[1]*e + fourth[2]*link + fourth[3]*two + fourth[4]*four)
        if d:
            t += (second[0] + second[1]*e + second[2]*link + second[3]*(c[0]!=c[1])
                  + second[4]*e*same + second[5]*two*(c[0]==c[3]))
        for r in (0,1,2,4):
            key = root(g,c,r)
            if not matrices.get((r,key)) and not (r==4 and cuts.get(key)):
                continue
            ids = {}
            for k, tag, entries in matrices.get((r,key), ()):
                if k not in ids:
                    ids[k] = (flag(g,c,r,range(r,r+k)),flag(g,c,r,range(r+k,r+2*k)))
                weight = weights[tag]
                if tag == 'density':
                    weight -= unit*d
                elif tag.startswith('pair'):
                    weight += unit*d*(int(tag[-1]) not in c[4:])
                elif tag == 'class':
                    weight -= unit*(c[5]==0)
                elif tag in ('min','max'):
                    weight += unit*bool(g & BIT[0,5])*(1 if tag=='min' else -1)
                t += weight * entries[ids[k]]
            if r==4 and cuts.get(key):
                left, right = ids[1] if 1 in ids else (flag(g,c,r,[4]),flag(g,c,r,[5]))
                for w, signs in cuts[key]:
                    x,y = signs[left],signs[right]
                    if x or y:
                        t += w*(unit*d*(1+x*y)-2*m)
        return t
    return score, unit


def main():
    assert __debug__
    with DATA.open() as f:
        data = json.load(f)
    s, unit = scorer(data)
    count = total = 0
    largest = None
    for orbit in orbits():
        count += 1
        total += len(orbit)
        value = F(sum(s(g,c) for g,c in orbit),len(orbit)*unit)
        if largest is None or value > largest:
            largest = value
        if value >= 0:
            print('failed',min(orbit),value,float(value),count)
            raise ValueError('orbit inequality')
    print('orbits', count, 'labelled states', total)
    print('largest average', largest)
    assert (count,total)==(307,622995)


if __name__ == "__main__":
    main()
