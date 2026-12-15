"""Finite checks for flat.md, using exact row operations over GF(101)."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as words
from math import comb

P = 101


def require(ok, *data):
    if not ok:
        raise AssertionError(data)


def subsets(items, bound):
    for size in range(min(len(items), bound) + 1):
        yield from combinations(items, size)


def parents(w):
    for i in range(len(w)):
        yield w[:i] + w[i+1:]


def insert(rows, vec):
    """Add one sparse row with the largest index as pivot."""
    vec = {j: v % P for j, v in vec.items() if v % P}
    while vec:
        pivot = max(vec)
        v = vec[pivot]
        if pivot not in rows:
            inv = pow(v, -1, P)
            rows[pivot] = {j: x*inv % P for j, x in vec.items()}
            return True
        for j, x in rows[pivot].items():
            value = (vec.get(j, 0)-v*x) % P
            if value:
                vec[j] = value
            else:
                vec.pop(j, None)
    return False


def independent(columns):
    rows = {}
    return all(insert(rows, dict(enumerate(col))) for col in columns)


def coefficient(j, exp, deg):
    # Coefficient of t^deg in u^j (1-t)^exp.
    d = deg-j
    if d < 0:
        return 0
    if exp < j:
        return comb(j-exp+d-1, d)
    return (-1)**d * comb(exp-j, d)


def block(classes, s, offset, bound):
    """classes is a tuple of tuples of element indices, with no coloops."""
    e = sum(classes, ())
    group = {x: i for i, c in enumerate(classes) for x in c}
    p = len(classes)
    require(p >= s and (p > s or min(map(len, classes)) >= 2))
    variables = tuple(range(offset, offset+len(e)-s))
    xs = {x: v for x, v in zip((x for c in classes for x in c[1:]), variables)}
    xclass = {v: group[x] for x, v in xs.items()}
    zs = variables[len(xs):]

    # Solve for the first s class sums using the Vandermonde equations.
    sums = [{} for _ in classes]
    for j, z in enumerate(zs, s):
        sums[j][z] = 1
        for i in range(s):
            a = -1
            for l in range(s):
                if i != l:
                    a = a*(j-l)*pow(i-l, -1, P) % P
            sums[i][z] = a
    image = {x: {v: 1} for x, v in xs.items()}
    for c, lin in zip(classes, sums):
        image[c[0]] = {**lin, **{xs[x]: -1 for x in c[1:]}}

    def grade(m):
        return min(s, len({xclass[i] for i in m if i in xclass})
                   + sum(i in zs for i in m))

    def key(m):
        return sum(i in xclass for i in m), m

    @lru_cache(None)
    def evaluate(delta):
        # Direct normal monomials from multiples of minimal nonfaces.
        rows = {}
        for f in subsets(e, bound):
            if f in delta or any(q not in delta for q in parents(f)):
                continue
            poly = {(): 1}
            for x in f:
                nxt = Counter()
                for m, a in poly.items():
                    for y, b in image[x].items():
                        nxt[tuple(sorted(m+(y,)))] += a*b
                poly = nxt
            for d in range(bound-len(f)+1):
                for v in words(variables, d):
                    insert(rows, {key(tuple(sorted(v+m))): a for m, a in poly.items()})
        out = {m: grade(m) for d in range(bound+1)
               for m in words(variables, d) if key(m) not in rows}
        expected = Counter()
        for f in delta:
            rank = min(s, len({group[x] for x in f}))
            for i in range(s-rank+1):
                for d in range(len(f)+i, bound+1):
                    expected[d, rank+i] += ((-1)**i * comb(s-rank, i)
                                             * coefficient(len(f), rank, d-i))
        require(Counter((len(m), g) for m, g in out.items()) == expected, delta)
        for m, g in out.items():
            if g == s or len(m) == bound:
                continue
            if zs:
                v = zs[0]
            else:
                occupied = {xclass[x] for x in m}
                v = next(x for x in variables if xclass[x] not in occupied)
            require(out.get(tuple(sorted(m+(v,)))) == g+1, delta, m)
        return out
    return evaluate


def product(first, second, cut, bound):
    @lru_cache(None)
    def evaluate(delta):
        families = {}
        for f in delta:
            i, j = tuple(x for x in f if x < cut), tuple(x for x in f if x >= cut)
            families.setdefault(j, set()).add(i)
        gamma = {}
        for j, fam in families.items():
            for x, g in first(frozenset(fam)).items():
                gamma.setdefault((x, g), set()).add(j)
        return {x+y: g+h for (x, g), fam in gamma.items()
                for y, h in second(frozenset(fam)).items() if len(x+y) <= bound}
    return evaluate


def test(blocks, seed):
    # Two core coordinates and a block diagonal quotient. The lift need
    # not be generic. Some duplicate columns deliberately remain parallel.
    s = sum(rank for rank, _ in blocks)
    r = s+2
    n = (r+1)**2//4+1
    core = [(1, x)+(0,)*s for x in range(n)]
    outside = []
    start = 0
    for rank, multiplicities in blocks:
        old = len(outside)
        classes = []
        for j, size in enumerate(multiplicities):
            classes.append(tuple(range(len(outside), len(outside)+size)))
            for _ in range(size):
                l = len(outside)
                a = (0, 0) if seed == 0 or l % 4 == 0 else (l*seed+1, l*l+3*seed)
                outside.append(a+(0,)*start+tuple(j**d for d in range(rank))
                               +(0,)*(s-start-rank))
        here = block(tuple(classes), rank, old-start, r)
        evaluate = here if not old else product(evaluate, here, old, r)
        start += rank

    k = len(outside)
    ideals = {}
    faces = Counter()
    for j in subsets(range(k), r):
        cols = [outside[x] for x in j]
        if not independent(cols):
            continue
        f = Counter(len(c) for c in subsets(range(n), 2)
                    if independent(cols+[core[x] for x in c]))
        faces.update({len(j)+i: z for i, z in f.items()})
        ideal = set()
        for i in range(max(f)+1):
            count = sum(f[l]*coefficient(l, r, i) for l in f)
            level = sorted(words(range(k, k+n-r), i), key=lambda m: m[::-1])
            require(0 <= count <= len(level), i, count)
            ideal.update(level[:count])
        require(all(ideal <= ideals[y] for y in parents(j)))
        ideals[j] = ideal

    total = set()
    extra = range(k-s, k)
    for v in ideals[()]:
        delta = frozenset(j for j in ideals if v in ideals[j])
        for m, g in evaluate(delta).items():
            for d in range(2-len(v)+g-len(m)+1):
                total.update(m+z+v for z in words(extra, d))
    actual = Counter(map(len, total))
    expected = [sum(faces[j]*coefficient(j, r, i) for j in faces)
                for i in range(r+1)]
    require([actual[i] for i in range(r+1)] == expected, blocks, seed)
    require({x for w in total for x in parents(w)} == {w for w in total if len(w) < r})
    return len(total), evaluate.cache_info().currsize


def main():
    cases = [
        [(2, (2, 2))],
        [(2, (2, 1, 2, 1))],
        [(3, (2, 1, 1, 2))],
        [(3, (1, 1, 1, 1, 1))],
        [(4, (1, 1, 1, 2, 1))],
        [(2, (2, 1, 1)), (2, (1, 1, 1))],
        [(1, (3,)), (2, (1, 1, 2))],
    ]
    values = [test(case, seed) for case in cases for seed in (0, 2, 7)]
    print(f"{len(values)} matroids, {sum(v[1] for v in values)} distinct fibres "
          f"within cases, {sum(v[0] for v in values)} monomials")


if __name__ == "__main__":
    main()
