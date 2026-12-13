"""Exact path, cyclotomic and extension checks in INVERSE.md."""

from functools import cache, reduce
from itertools import combinations
from math import gcd, prod
from pathlib import Path
import json

import sympy as sp

from cayley import basis, check_rows, chords, toggles
from solvable import Z, ladder, phi, polynomial

DATA = json.loads(Path(__file__).with_name("inverse.json").read_text())


def paths(words, start, adjacent):
    assert len(words) == 3 and len({len(w) for w in words}) == 1
    length = len(words[0])
    assert length in (2, 4, 8, 16, 32)
    points = [start]
    ends = []
    for word in words:
        x = start
        for c in word:
            x = adjacent(x, c)
            points.append(x)
        ends.append(points.pop())
    assert len(set(ends)) == 1
    points.append(ends[0])
    assert len(set(points)) == 3 * length - 1
    return points


@cache
def factors(coefficients, cutoff):
    f = polynomial(coefficients)
    assert not f.is_zero
    content, ff = f.factor_list()
    ignored = {phi(i) for i in range(1, cutoff+1)} | {sp.Poly(Z, Z)}
    return abs(int(content)), tuple(g for g, _ in ff if g not in ignored)


def exclude_common_root(guards, cutoff):
    # Integer factors are handled by adding their primes directly.
    sets = []
    primes = set()
    for comparisons in guards:
        retained = set()
        for d in comparisons:
            content, ff = factors(d, cutoff)
            primes.update(map(int, sp.factorint(content)))
            if content > 1:
                retained.add(sp.Poly(content, Z))
            retained.update(ff)
        sets.append(retained)
    for f in sets[0]:
        if f.degree() < 1:
            continue
        value = gcd(*(prod(abs(int(f.resultant(g))) for g in group) for group in sets[1:]))
        assert value > 0
        primes.update(map(int, sp.factorint(value)))
    for p in primes:
        polys = [sp.Poly(prod(g.as_expr() for g in group), Z, modulus=p) for group in sets]
        common = reduce(sp.gcd, polys)
        assert not common.is_zero
        for f in [Z] + [Z**j-1 for j in range(1, cutoff+1)]:
            h = sp.Poly(f, Z, modulus=p)
            while (d := common.gcd(h)).degree() > 0:
                common = common.exquo(d)
        assert common.degree() == 0, (p, common)
    return sorted(primes)


def check_strip():
    guards = []
    for width, start, words in DATA['wide']:
        assert 1 <= width <= 5
        marks = [tuple(int(i == j) for j in range(width)) for i in range(width)]
        guards.append(ladder(start, words, marks))
    print("Geometric strip, characteristics checked:", exclude_common_root(guards, 6))


def power_table(order, modulus, p):
    coeff = tuple(reversed(list(map(int, modulus.all_coeffs()))))
    assert coeff[-1] == 1
    v = (1,) + (0,)*(modulus.degree()-1)
    powers = []
    for _ in range(order):
        powers.append(v)
        v = tuple(x-v[-1]*y for x, y in zip((0,) + v[:-1], coeff))
        if p:
            v = tuple(x % p for x in v)
    assert v == powers[0]
    return powers


def marked(key, modulus, p):
    kind, n = key[0], int(key[1:])
    order = {'C': n, 'M': 2*n, 'Z': 1}[kind]
    powers = power_table(order, modulus, p)

    def step(state, char):
        i, x = state
        side, j = divmod(i, n)
        if char == 'x':
            i = (i+n) % (2*n)
            d = (1-2*side) if kind != 'Z' else 0
            v = powers[j] if d else powers[0]
        else:
            assert char in '+-'
            s = 1 if char == '+' else -1
            i = (i+s) % (2*n) if kind == 'M' else side*n + (j+s) % n
            d = s*(1-2*side) if kind == 'Z' else 0
            v = powers[0]
        y = tuple(a+d*b for a, b in zip(x, v))
        return i, tuple(a % p for a in y) if p else y

    return (0, (0,)*modulus.degree()), step


def small_factors(order, p):
    if order == 1:
        yield sp.Poly(Z-1, Z, modulus=p)
        return
    F = sp.Poly(phi(order).as_expr(), Z, modulus=p)
    irreducibles = [g for g, e in F.factor_list()[1]]
    yield from irreducibles
    if order in (3, 5):
        # Also test the union of each orbit of roots with its inverse orbit.
        pairs = set()
        for g in irreducibles:
            rev = sp.Poly.from_list(g.all_coeffs()[::-1], Z, modulus=p).monic()
            assert rev in irreducibles
            if rev != g:
                pairs.add(g*rev)
        yield from pairs


def check_small():
    alternatives = {(k, p, tuple(f)): w for k, p, f, w in DATA['residual']}
    assert len(alternatives) == len(DATA['residual'])
    assert set(DATA['small']) == {'M2','M4','C3','C5','Z3','Z5','Z7'}
    missing = set()
    used = set()
    for key, triples in DATA['small'].items():
        kind, n = key[0], int(key[1:])
        order = {'C': n, 'M': 2*n, 'Z': 1}[kind]
        common = 0
        for w in triples:
            points = paths(w, *marked(key, phi(order), 0))
            value = prod(abs(int(phi(order).resultant(polynomial(tuple(a-b for a, b in zip(u,v))))))
                         for (i,u), (j,v) in combinations(points, 2) if i == j)
            assert value > 0
            common = gcd(common, value)
        assert common
        for prime in sp.factorint(common):
            p = int(prime)
            if order % p == 0 or (p == 2 and kind != 'C'):
                continue
            for g in small_factors(order, p):
                f = tuple(int(x) % p for x in g.all_coeffs()[::-1]) if order != 1 else (0,1)
                row = key,p,f
                state = marked(key, g, p)
                for w in triples:
                    try:
                        paths(w, *state)
                    except AssertionError:
                        continue
                    break
                else:
                    if row in alternatives:
                        paths(alternatives[row], *state)
                        used.add(row)
                    else:
                        missing.add(row)
    assert missing == {('M2',5,(2,1)), ('M2',5,(3,1)), ('Z3',3,(0,1))}
    assert used == set(alternatives)
    print("Small charts:", len(used), "extra word triples, residual cases", sorted(missing))


def check_translation():
    for values, words in [
        ([1, 2, 4, 8], ('+x-x-x+++x--x-x+', '-x++x+x-x--x++x-', 'x-x+++x---x++x-x')),
        ([1, 2, 4, 3, 6, 7, 5], ('+x+x-x++', '-x++x++x', 'x+++x+x-')),
    ]:
        def step(state, c):
            i, u = state
            if c == 'x':
                return i, u ^ values[i]
            assert c in '+-'
            i += 1 if c == '+' else -1
            assert 0 <= i < len(values)
            return i, u
        paths(words, (1,0), step)


def label_symmetry(graph):
    # The orbit argument needs the same labels from every translated root.
    for root in range(len(graph)):
        image = {0: root}
        queue = [0]
        for x in queue:
            for y, z in zip(graph[x], graph[image[x]]):
                if y not in image:
                    image[y] = z
                    queue.append(y)
                assert image[y] == z
        assert len(image) == len(set(image.values())) == len(graph)


def double_lattice(graph, doubled):
    number = chords(graph)
    # Slot mod 3 and parity give exactly the slot mod 6 of the indicated cover.
    signature = lambda x: ((x % 6) % 3 + 3*(x // 6), x % 2)
    assert len({signature(x) for x in range(len(doubled))}) == 2*len(graph)
    for x, adj in enumerate(doubled):
        i, p = signature(x)
        for j, y in enumerate(adj):
            assert signature(y) == (graph[i][j], p ^ int(j != 2))
    potential = {0: 0}
    queue = [0]
    for u in queue:
        for j, v in enumerate(graph[u]):
            if (u,v) not in number and (v,u) not in number and v not in potential:
                potential[v] = potential[u] ^ int(j != 2)
                queue.append(v)
    m = len(number)
    chi = [0]*m
    for (u,v), i in number.items():
        chi[i] = potential[u] ^ potential[v] ^ int(graph[u].index(v) != 2)
    t = chi.index(1)
    return basis([tuple(int(i==j) + chi[i]*int(j==t) for j in range(m)) for i in range(m)])


def small_graphs():
    tetra = toggles([1,2,3], False)
    doubled = toggles([1,2,3]*2, False)
    four = [[(i+1) % 4 + 4*t, (i-1) % 4 + 4*t,
             (i+2) % 4 + 4*((t+2**i) % 5)]
            for t in range(5) for i in range(4)]
    central = [[(i+(-1)**s) % 3 + 3*s + 6*((t+1) % 3),
                (i-(-1)**s) % 3 + 3*s + 6*((t-1) % 3), i + 3*(1-s) + 6*t]
               for t in range(3) for s in range(2) for i in range(3)]
    return tetra, doubled, four, central


def check_extensions():
    tetra, doubled, four, central = small_graphs()
    for graph in [tetra, doubled, four, central]:
        label_symmetry(graph)
    lattice = double_lattice(tetra, doubled)
    check_rows(tetra, 'aacaacbc', DATA['TETRA'], (lattice,))
    check_rows(doubled, 'aaacaaac', DATA['APLUS'])
    check_rows(four, 'aaaa', DATA['FOUR'])
    check_rows(central, 'acacbcbc', DATA['C33'])


if __name__ == '__main__':
    check_translation()
    check_strip()
    check_small()
    check_extensions()
