"""Exact finite configurations for TOWERS.md. No search or numerical tolerance."""

from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path

from sympy import factorint

from solvable import DATA as HAAR

CERT = json.loads(Path(__file__).with_name("towers.json").read_text())


def trace(start, step, w):
    points = [start]
    for c in w:
        points.append(step(points[-1],c))
    return points


def check(family, start, step, row):
    kind, w, path, last = row
    lengths = []
    for word in [w,path,last]:
        r = word.count('b')
        h = len(word)-r
        if family == 'W':
            assert h == 3*r
            length = 4*r  # Normalize to parameter b = 1.
        elif family == 'U':
            length = 2*h+r
        else:
            assert family == 'D'
            length = len(word)
        assert length in (2,4,8,16,32)
        lengths.append(length)
    assert len(set(lengths)) == 1
    x = trace(start,step,w)
    y = trace(start,step,path)
    if kind == 'theta':
        z = trace(start,step,last)
        assert x[-1] == y[-1] == z[-1]
        vertices = x + y[1:-1] + z[1:-1]
    else:
        assert kind == 'bar' and lengths[0] >= 4
        z = trace(y[-1],step,last)
        assert x[0] == x[-1] and z[0] == z[-1]
        vertices = x[1:-1] + y + z[1:-1]
    assert len(vertices) == len(set(vertices))
    return vertices


def dipole(s, p=0):
    def step(v,c):
        i,t = v
        j = i+(1-2*t)*(0,1,s)['aAb'.index(c)]
        return (j % p if p else j), 1-t
    return step


def dipoles():
    pending = {(0,2),(0,3)}
    for p in (13,17):
        for k in range(2,p):
            normalized = min((c-a)*pow((b-a) % p,-1,p) % p
                             for a,b,c in permutations((0,1,k)))
            pending.add((p,normalized))
    for key,row in CERT['D'].items():
        p,s = map(int,key.split())
        pending.remove((p,s))
        kind,t,*words = row
        pts = check('D',(0,t),dipole(s,p),[kind,*words])
        if not p:
            assert all(abs(i-j)<19 for (i,t),(j,u) in combinations(pts,2) if t==u)
    assert not pending
    print('Distinct dipole marks:', len(CERT['D']), 'charts')


def grid(v,c):
    i,j,t = v
    if c == 'b':
        return i,j,1-t
    assert c in 'aA'
    k = 1 if c == 'a' else -1
    return i+(1-t)*k,j+t*k,t


def rail(a,b,p=0):
    def step(v,c):
        i,t = v
        if c == 'b':
            return i,1-t
        assert c in 'aA'
        j = i+(a if t==0 else b)*(1 if c=='a' else -1)
        return (j % p if p else j),t
    return step


def canonical(a,b,p):
    j = b*pow(a,-1,p) % p
    k = pow(j,-1,p)
    return min(j,p-j,k,p-k)


def rails(family):
    data = CERT[family]
    pts = check(family,(0,0,0),grid,['theta',*data['initial']])
    rational = set()
    for (i,j,t),(k,h,u) in combinations(pts,2):
        if t != u:
            continue
        a,b = abs(i-k),abs(j-h)
        assert 0 < max(a,b) < 13
        if a*b:
            rational.add(Fraction(max(a,b),min(a,b)))
    if family == 'U':
        rational.discard(Fraction(1))
    assert {str(f) for f in rational} == set(data['ratios'])
    required = set()
    for f in rational:
        a,b = f.denominator,f.numerator
        kind,t,*words = data['ratios'][str(f)]
        pts = check(family,(0,t),rail(a,b),[kind,*words])
        for (i,r),(j,s) in combinations(pts,2):
            if r != s:
                continue
            for prime in factorint(abs(i-j)):
                p = int(prime)
                if p < 13:
                    continue
                k = canonical(a,b,p)
                if family=='U' and (k==1 or (p,k)==(13,5)):
                    continue
                required.add((p,k))
    count = len(required)
    for key,row in data['reduced'].items():
        p,k = map(int,key.split())
        required.remove((p,k))
        kind,t,*words = row
        check(family,(0,t),rail(1,k,p),[kind,*words])
    assert not required
    print(family, len(rational), 'rational slopes and', count, 'finite reductions')


def chain(values,p=0):
    def step(v,c):
        i,t,j = v
        assert c in 'aAb'
        i += (1-2*t)*values[j]*int(c == 'A')
        j += (1-2*t)*int(c == 'b')
        assert 0 <= j < len(values)
        return (i % p if p else i),1-t,j
    return step


def chains():
    # The first coordinate is translation inside a column.
    words = [w.translate(str.maketrans('1xy','aAb')) for w in HAAR['lattice']['0 0'].split()]
    pts = check('D',(0,0,3),chain([1]*6),['theta',*words])
    assert all(abs(i-j)<13 for (i,t,r),(j,u,s) in combinations(pts,2) if (t,r)==(u,s))
    for values,root,words in [
        ([1,1,5],0,['babAabAa','aAaAaAbA','AababAab']),
        ([1,5,5],0,['babaAbab','aAbaAbAa','AabaAbaA']),
        ([1,5,1,5],1,['baAaAaAa','aAbabAab','AbaAbabA']),
    ]:
        check('D',(0,0,root),chain(values,13),['theta',*words])
    print('Common shifts and the three mixed 13-chains checked')


if __name__ == '__main__':
    dipoles()
    rails('U')
    rails('W')
    chains()
