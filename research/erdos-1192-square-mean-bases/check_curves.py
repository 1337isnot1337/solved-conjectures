"""Exact small checks for polynomial-curve tests. No asymptotic estimates are tested."""
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def determinant(columns, p):
    a = list(map(list, columns))
    v = 1
    for i in range(len(a)):
        u = next((j for j in range(i, len(a)) if a[j][i] % p), None)
        if u is None:
            return 0
        if u != i:
            a[u], a[i] = a[i], a[u]
            v = -v
        v = v * a[i][i] % p
        inv = pow(a[i][i], -1, p)
        for j in range(i+1, len(a)):
            c = inv * a[j][i]
            for k in range(i, len(a)):
                a[j][k] = (a[j][k] - c*a[i][k]) % p
    return v


def frame(a, r, p, extra=False):
    # Coefficients are indexed from the highest power downwards.
    cols = [tuple(comb(k, j)*pow(a, k-j, p) % p if k >= j else 0
                  for k in range(r)) for j in range(r)]
    if extra:
        cols.append(cols[-1])
    return cols


def combine(cols, scalars, p):
    return tuple(sum(a*b for a, b in zip(row, scalars)) % p for row in zip(*cols))


def values(curve, t, p, order=0):
    deg = len(curve)
    factors = [comb(j, order)*factorial(order)*pow(t, j-order, p)
               if j >= order else 0 for j in range(deg, 0, -1)]
    return combine(curve, factors, p)


def power_sums(coeffs, d, p):
    # Monic T^e + c[0] T^(e-1) + ... + c[e-1].
    e = len(coeffs)
    s = []
    for k in range(1, d+1):
        v = k*coeffs[k-1] if k <= e else 0
        v += sum(coeffs[i-1]*s[k-i-1] for i in range(1, min(e, k-1)+1))
        s.append(-v % p)
    return s[::-1]


def strip_roots(coeffs, p):
    c = [1, *coeffs]
    for x in range(p):
        while len(c) > 1:
            q = [1]
            for b in c[1:]:
                q.append((b + x*q[-1]) % p)
            if q[-1]:
                break
            c = q[:-1]
    return len(c) == 1


def test_covers():
    tests = points = nonsplit = 0
    for r, p in [(3, 5), (3, 7), (4, 5)]:
        curves = [frame(a, r, p, extra=(a == 1)) for a in range(3)]
        for seq in combinations_with_replacement(range(3), r):
            types = sorted(Counter(seq).items())
            top = [v for i, e in types for v in curves[i][:e]]
            require(determinant(top, p) != 0, (r, p, seq))
            direct = Counter()
            for t in product(range(p), repeat=r):
                components = [values(curves[i], u, p) for i, u in zip(seq, t)]
                direct[combine(components, [1]*r, p)] += 1
            unordered = Counter()
            split = set()
            for c in product(range(p), repeat=r):
                components = []
                start = 0
                ok = True
                for i, e in types:
                    coeffs = c[start:start+e]
                    ok &= strip_roots(coeffs, p)
                    components.append(combine(curves[i], power_sums(coeffs, len(curves[i]), p), p))
                    start += e
                y = combine(components, [1]*len(types), p)
                unordered[y] += 1
                if ok:
                    split.add(y)
            h = prod(comb(len(curves[i]), e) for i, e in types)
            require(max(unordered.values()) <= h, (h, r, p, seq))
            require(max(direct.values()) <= h*prod(factorial(e) for _, e in types), seq)
            require(set(direct) == split, (seq, direct.keys() ^ split))
            nonsplit += len(set(unordered) - split)
            tests += 1
            points += p**r
    require(nonsplit > 0, "missing nonsplit control")
    print(tests, "types,", points, "tuples per method,", nonsplit, "targets lost to nonsplitting")


def test_folds():
    examples = folds = collisions = 0
    for r, p in [(3, 7), (3, 11), (4, 7)]:
        a = frame(0, r, p)
        b = frame(1, r, p)
        opposite = lambda f: [tuple(-x % p for x in v) for v in f]
        profiles = [[a]*r, [frame(i, r, p) for i in range(r)],
                    [a, opposite(a), b] if r == 3 else [a, opposite(a), b, opposite(b)]]
        for curves in profiles:
            table = [[[values(f, x, p, j) for j in range(3)] for x in range(p)]
                     for f in curves]
            regular = Counter()
            found = 0
            for t in product(range(p), repeat=r):
                vals, v, acc = zip(*(tab[x] for tab, x in zip(table, t)))
                if determinant(v, p):
                    regular[combine(vals, [1]*r, p)] += 1
                    continue
                # A nonzero row of signed cofactors gives a kernel relation.
                for row in range(r):
                    w = []
                    for i in range(r):
                        e = tuple(int(k == row) for k in range(r))
                        w.append(determinant(v[:i] + (e,) + v[i+1:], p))
                    if any(w):
                        break
                if not any(w):
                    continue
                require(not any(combine(v, w, p)), (p, t, w))
                slope = sum(w[i]*determinant(v[:i]+(acc[i],)+v[i+1:], p)
                            for i in range(r)) % p
                # Test the same condition independently by column span.
                vec = combine(acc, [z*z for z in w], p)
                transverse = any(determinant(v[:i]+(vec,)+v[i+1:], p) for i in range(r))
                require(bool(slope) == transverse, (t, w, slope, vec))
                found += bool(slope)
            pairs = sum(c*(c-1) for c in regular.values())
            require(found and pairs, (r, p, curves, found, pairs))
            examples += 1
            folds += found
            collisions += pairs
    print(examples, "maps,", folds, "folds,", collisions, "ordered regular collisions")


def test_derangements():
    count = 0
    for h, order in product(range(1, 6), (1, 2, 3, 6)):
        missed = 0
        # A translation on an ordering torsor fixes a point iff it is the identity.
        for perm in permutations(range(h)):
            fixed = [i for i in range(h) if perm[i] == i]
            for tags in product(range(order), repeat=h):
                missed += all(tags[i] for i in fixed)
                count += 1
        predicted = sum(Fraction((-1)**j, factorial(j)*order**j) for j in range(h+1))
        require(predicted == Fraction(missed, factorial(h)*order**h), (h, order))
    print(count, "permutations with internal translations")


if __name__ == "__main__":
    test_covers()
    test_folds()
    test_derangements()
