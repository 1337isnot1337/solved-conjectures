"""Exact checks for the three-copy step in COMPOSITION.md. Python standard library only."""
import itertools
from collections import defaultdict

PAIRS = [(0, 1, 2), (0, 2, 1), (1, 2, 0)]  # i, j and the third index k


def value(p, f, c):
    total = -3*f[0]*f[1]*f[2] + c[0]*c[1]*c[2] + p[0]*p[1]*p[2]*(1 + c[0]*c[1]*c[2])
    for i, j, k in PAIRS:
        total += f[i]*f[j] + c[i]*c[j]*f[k]
        total += p[k]*((1-f[i])*(1-f[j]) - c[i]*c[j]) - p[i]*p[j]*(1-f[k])
    return total


def mul(a, b):
    out = defaultdict(int)
    for s, x in a.items():
        for t, y in b.items():
            out[s | t] += x*y
    return {s: x for s, x in out.items() if x}


def add(*terms):
    out = defaultdict(int)
    for k, a in terms:
        for s, x in a.items():
            out[s] += k*x
    return {s: x for s, x in out.items() if x}


def step(phi, size, omega):
    """Monomials are bit masks: three copies of phi, then three blocks of omega variables."""
    f = [{s << (i*size): x for s, x in phi.items()} for i in range(3)]
    c = [{((1 << size)-1) << (i*size): 1} for i in range(3)]
    p = [{((1 << omega)-1) << (3*size+i*omega): 1} for i in range(3)]
    ccc = mul(mul(c[0], c[1]), c[2])
    ppp = mul(mul(p[0], p[1]), p[2])
    terms = [(1, ccc), (1, ppp), (1, mul(ppp, ccc))]
    for i, j, k in PAIRS:
        ff = mul(f[i], f[j])
        cc = mul(c[i], c[j])
        terms += [(1, ff), (1, mul(cc, f[k])),
                  (1, mul(p[k], add((1, {0: 1}), (-1, f[i]), (-1, f[j]), (1, ff), (-1, cc)))),
                  (-1, mul(mul(p[i], p[j]), add((1, {0: 1}), (-1, f[k]))))]
        if k == 2:
            terms.append((-3, mul(ff, f[2])))
    return add(*terms)


def main():
    states = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
    for p in itertools.product((0, 1), repeat=3):
        for st in itertools.product((0, 1, 2), repeat=3):
            assert value(p, [states[a][0] for a in st], [states[a][1] for a in st]) in (0, 1)
    assert value((1, 1, 1), (0, 0, 0), (1, 1, 1)) == 0
    print('216 values are 0 or 1, and the value at all ones is 0')

    base = {0: 1, 1: -1, 2: -1, 3: 1}
    f12 = step(base, 2, 2)
    size = lambda s: bin(s).count('1')
    neg = max(size(s) for s, x in f12.items() if x < 0)
    pos = max(size(s) for s, x in f12.items() if x > 0 and s != 4095)
    assert (neg, pos, f12[4095], sum(f12.values())) == (5, 6, 1, 0) and mul(f12, f12) == f12
    print(f'(12, 5, 6): {len(f12)} terms, F*F = F')

    # Second step: variables of the copies count twice, and one variable stands for each block of 25.
    f147 = step(f12, 12, 1)
    low = (1 << 36)-1
    weight = lambda s: 2*size(s & low) + 25*size(s >> 36)
    full = (1 << 39)-1
    neg = max(weight(s) for s, x in f147.items() if x < 0)
    pos = max(weight(s) for s, x in f147.items() if x > 0 and s != full)
    assert (weight(full), neg, pos, f147[full], sum(f147.values())) == (147, 60, 75, 1, 0)
    print(f'(147, 60, 75): {len(f147)} terms before the substitution')


if __name__ == '__main__':
    main()
