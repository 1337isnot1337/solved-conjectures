"""Exact path and extension checks for PAIRS.md. Run with assertions enabled."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
import json
from math import gcd, prod
from pathlib import Path

import sympy as sp

from cayley import basis
from inverse import label_symmetry, paths, power_table, small_graphs
from solvable import Z, norm, phi

DATA = json.loads(Path(__file__).with_name("pairs.json").read_text())
LETTERS = 'aAbB'


def phase(n, i, j):
    return min(tuple(sorted(min(t*k % n, -t*k % n) for k in (i,j)))
               for t in range(1,n) if gcd(t,n) == 1)


def strip(n, a, b):
    cols = {a*k % n for k in range(6)}
    return n//gcd(n,a) >= 7 and cols.isdisjoint((i+b) % n for i in cols)


def check_phase():
    table = DATA['phase']
    used = set()
    small = set()
    for n in range(3,31):
        marks = {phase(n,i,j) for i,j in combinations_with_replacement(range(n//2+1), 2)
                 if gcd(n,i,j) == 1 and (n % 2 or (i+j) % 2)}
        for i,j in marks:
            if 2*j == n or strip(n,i,j) or strip(n,j,i):
                continue
            if (i,j) == (0,1) or (i,j) == (1,1):
                continue
            key = f'{n} {i} {j}'
            if key in table:
                paths(table[key].split(), 0, lambda u,c: (u + (i,-i,j,-j)[LETTERS.index(c)]) % n)
                used.add(key)
            else:
                small.add((n,i,j))
    assert small == {(n,1,2) for n in (8,9,10)} and used == set(table)
    print(len(used), 'cyclic path triples, remaining phases', sorted(small))


def field_paths(words, n, m, modulus, p):
    powers = power_table(n, modulus, p)

    def step(state, c):
        i, v = state
        j = (i + (1,-1,m,-m)[LETTERS.index(c)]) % n
        if c in 'bB':
            s = 1 if c == 'b' else -1
            w = powers[i if s == 1 else j]
            v = tuple(a+s*b for a,b in zip(v,w))
            if p:
                v = tuple(a % p for a in v)
        return j,v

    return paths(words, (0,(0,)*modulus.degree()), step)


def guards(points):
    return {tuple(a-b for a,b in zip(x,y))
            for (i,x),(j,y) in combinations(points,2) if i == j}


def check_two():
    for n in (8,9,10):
        common = 0
        for words in DATA['two'][str(n)]:
            points = field_paths(words, n, 2, phi(n), 0)
            h = prod(norm(n, d) for d in guards(points))
            assert h
            common = gcd(common,h)
        assert common
        while gcd(common,n) > 1:
            common //= gcd(common,n)
        assert common == 1
    print('Order 8, 9 and 10 charts checked')


def linear(m, width, start, words, values=None, p=0):
    assert m in (0,1) and 0 <= start < width
    r = width-m
    if values is None:
        values = [tuple(int(i==j) for i in range(r)) for j in range(r)]
    assert len(values) == r

    def step(state,c):
        i, v = state
        j = i + (1,-1,m,-m)[LETTERS.index(c)]
        assert 0 <= j < width
        if c in 'bB':
            s = 1 if c == 'b' else -1
            w = values[i if s == 1 else j]
            v = tuple(a+s*b for a,b in zip(v,w))
            if p:
                v = tuple(a % p for a in v)
        return j,v

    return guards(paths(words, (start,(0,)*len(values[0])), step))


def check_axial():
    # Test independent increments in characteristics 2, 3 and 5.
    required = set()
    seen = set()
    for p,m,width,s,w in DATA['low']:
        linear(m,width,s,w,p=p)
        seen.add((p,m))
        for n in range(3,p**(width-m-1)):
            if n % p == 0 or (m and n % 2 == 0):
                continue
            F = sp.Poly(phi(n).as_expr(),Z,modulus=p)
            for g,k in F.factor_list()[1]:
                if g.degree() < width-m:
                    required.add((m,n,p,tuple(int(t) % p for t in g.all_coeffs()[::-1])))
    assert seen == {(2,1),(3,0),(3,1),(5,0),(5,1)}

    # First try two formal increments. Normalize a ratio up to inversion.
    slopes = set()
    for m in (0,1):
        width, s, words = DATA['initial'][m]
        assert width-m == 2
        for u,v in linear(m,width,s,words):
            assert 0 < max(abs(u),abs(v)) <= 5
            if u*v and abs(u) != abs(v):
                f = Fraction(-u,v) if abs(u)>abs(v) else Fraction(-v,u)
                slopes.add((m,f.numerator,f.denominator))

    count = len(slopes)
    for m,a,b,width,s,words in DATA['slopes']:
        slopes.remove((m,a,b))
        r = width-m
        values = [(a**j * b**(r-1-j),) for j in range(r)]
        q = prod(abs(d) for d, in linear(m,width,s,words,values))
        q *= prod(abs(a**j-b**j) for j in range(3,width))
        assert q > 0
        for prime in sp.factorint(q):
            p = int(prime)
            if p <= 5:
                continue
            z = a*pow(b,-1,p) % p
            n = int(sp.n_order(z,p))
            if n >= 3 and (not m or n % 2):
                required.add((m,n,p,((-z) % p,1)))
    assert not slopes
    print(count, 'rational slopes and', len(required), 'residual field charts')
    for m,n,p,f,w in DATA['residual']:
        required.remove((m,n,p,tuple(f)))
        field_paths(w,n,m,sp.Poly.from_list(f[::-1],Z,modulus=p),p)
    assert not required


def check_dihedral():
    for t, words in [(1, ('baBa','abaB','AbAb')), (2, ('baba','abab','AbAB'))]:
        def step(state, c):
            i,j,k = state
            if c in 'aA':
                d = 1 if c == 'a' else -1
                return (i+d*(-1)**j) % 3, j, (k+d) % 3
            assert c in 'bB'
            return i, 1-j, (k+t*(j-int(c == 'B'))) % 3
        paths(words, (0,0,0), step)

    def cylinder(state, c):
        i,j = state
        k = j + (0,0,1,-1)[LETTERS.index(c)]
        assert 0 <= k <= 2
        return (i + (1,-1,0,0)[LETTERS.index(c)]) % 4, k

    paths(('baba','aabb','AbbA'), (0,0), cylinder)
    plane = paths(('baaaBBBA','aaBAABaa','ABBBaaab'), (0,0),
                  lambda u,c: (u[0]+(1,-1,0,0)[LETTERS.index(c)],
                               u[1]+(0,0,1,-1)[LETTERS.index(c)]))
    assert all(max(t)-min(t) <= 4 for t in zip(*plane))
    print('Central layer and product charts checked')


def double_test(graph, rows):
    """Check a nontrivial elementary abelian layer where b^2 survives."""
    label_symmetry(graph)
    assert all(len(r) == 4 and r[2] == r[3] for r in graph)
    order = len(graph)
    # A positive arc a or b is one edge, even if the reverse
    # positive b at its other end has the same pair of vertices.
    def key(u, j):
        return (u, j) if j % 2 == 0 else (graph[u][j], j-1)

    queue = [0]
    seen = {0}
    tree = set()
    for u in queue:
        for j, v in enumerate(graph[u]):
            assert graph[v][j ^ 1] == u
            if v not in seen:
                seen.add(v)
                queue.append(v)
                tree.add(key(u, j))
    assert len(seen) == order
    chords = [(u,j) for u in range(order) for j in (0,2) if (u,j) not in tree]
    number = {edge: i for i, edge in enumerate(chords)}
    rank = len(chords)

    @cache
    def trace(root, word):
        u = root
        x = [0]*rank
        for c in word:
            j = LETTERS.index(c)
            edge = key(u, j)
            if edge in number:
                x[number[edge]] += 1 if j % 2 == 0 else -1
            u = graph[u][j]
        return u, tuple(x)

    def difference(s, t, root=0):
        u, x = trace(root, s)
        v, y = trace(root, t)
        assert u == v
        return tuple(a-b for a,b in zip(x,y))

    @cache
    def orbit(s, t):
        return basis([difference(s, t, root) for root in range(order)])

    two = tuple(tuple(2*int(i == j) for i in range(rank)) for j in range(rank))
    queue = [()]
    proved = set()
    index = 0
    for h in queue:
        if h in proved:
            continue
        proved.add(h)
        if basis(h + (difference('bb', ''),)) == h:
            continue
        row = rows[index]
        index += 1
        if row == '2':
            assert basis(h + (difference('bbbb', ''),)) == h
            enlarged = basis(h + two)
            assert enlarged != h
            queue.append(enlarged)
            continue
        words = row.split()
        assert len(words) == 3 and len({len(s) for s in words}) == 1
        length = len(words[0])
        assert length in (2, 4, 8, 16, 32)
        assert basis(h + tuple(difference(words[0], t) for t in words[1:])) == h
        fibers = defaultdict(list)
        for w in words:
            for i in range(1, length):
                fibers[trace(0, w[:i])[0]].append(w[:i])
        fibers[0].append('')
        fibers[trace(0, words[0])[0]].append(words[0])
        assert sum(map(len, fibers.values())) == 3*length-1
        extra = {orbit(s,t) for f in fibers.values() for s,t in combinations(f, 2)}
        children = {basis(h + L) for L in extra}
        assert h not in children
        queue.extend(sorted(children))
    assert index == len(rows)
    print(order, 'vertices, doubled step,', index, 'nonterminal lattices')


if __name__ == '__main__':
    check_phase()
    check_two()
    check_axial()
    check_dihedral()
    for key,graph in zip('TDFZ',small_graphs(),strict=True):
        double_test([list(row) + [row[-1]] for row in graph], DATA[key])
