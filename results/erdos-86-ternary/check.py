"""Exact upper and lower certificates for the three-label bounds."""
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path

AXES = (1, 2, 4, 8)
ROOTS = ("-", "0000", "0001", "0011", "0012")
UNIT = 10**12
EDGES = [(x, x + i) for x in range(16) for i in AXES if not x & i]
SQUARES = [[(x - i, x - j, x - i - j) for i, j in combinations(AXES, 2)
            if x & i and x & j] for x in range(16)]
MAPS = [tuple(x ^ sum(i for k, i in enumerate(p) if v >> k & 1)
              for v in range(16)) for p in permutations(AXES) for x in range(16)]
COLORS = list(permutations(range(3)))


def require(ok):
    if not ok:
        raise ValueError("certificate check failed")


def solutions(a=(), top=-1):
    x = len(a)
    if x == 16:
        yield a
        return
    for d in range(min(top + 2, 3)):
        if all(d in (a[y], a[z]) or a[w] in (a[y], a[z])
               for y, z, w in SQUARES[x]):
            yield from solutions(a + (d,), max(d, top))


def representatives():
    seen = set()
    for a in solutions():
        if a not in seen:
            yield a
            for p in MAPS:
                rename = {}
                seen.add(tuple(rename.setdefault(a[x], len(rename)) for x in p))


def square_type(t):
    a, b, c, d = t
    return 27*a + 9*b + 3*c + d


def vertex_type(a, b, d):
    return 9*min(a, b) + 3*max(a, b) + d


def counts(a):
    """Average over the cube symmetries and color names, omitting the divisor."""
    result = Counter()
    for p in MAPS:
        for color in COLORS:
            r, i, j, ij, k, ik, jk, ijk, l, il, jl, ijl, kl = (
                color[a[x]] for x in p[:13])
            if r == 0:
                result["-", vertex_type(i, j, ij), vertex_type(k, l, kl)] += 1
            if r == i == 0 and (j, ij) in ((0, 0), (0, 1), (1, 1), (1, 2)):
                s = f"00{j}{ij}"
                result[s, square_type((k, ik, jk, ijk)), square_type((l, il, jl, ijl))] += 1
    return result


def positive(table):
    """Fraction-free elimination checks all leading principal minors."""
    keys = sorted(table)
    a = [[table[i].get(j, 0) for j in keys] for i in keys]
    n = len(keys)
    require(n > 0)
    require(all(a[i][j] == a[j][i] for i in range(n) for j in range(i)))
    prev = 1
    for k in range(n):
        pivot = a[k][k]
        require(pivot > 0)
        for i in range(k + 1, n):
            for j in range(k + 1, i + 1):
                a[i][j], rem = divmod(a[i][j]*pivot - a[i][k]*a[j][k], prev)
                require(rem == 0)
        prev = pivot



def check_paths():
    # Rows and columns label the even and odd parts, respectively.
    p4 = {(0, 0), (1, 0), (1, 1)}
    p5 = p4 | {(2, 1)}
    rules = {"P4": p4, "P4+2": p4 | {(2, 2)}, "P5": p5, "P6": p5 | {(2, 2)}}
    data = json.loads(Path(__file__).with_name("paths.json").read_text())
    scale = 10**9
    step = (1, 2, 4)
    edges = [(x, x ^ i) for x in (0, 3, 5, 6) for i in step]
    faces = [[(x, y) for x, y in edges if (x & i) == (y & i) == b]
             for i in step for b in (0, i)]
    for name, rule in rules.items():
        grams = []
        for row in data[name]:
            g = {i: {} for i in range(9)}
            indices = ((i, j) for i in range(9) for j in range(i + 1))
            for (i, j), v in zip(indices, row, strict=True):
                require(type(v) is int)
                g[i][j] = g[j][i] = v
            positive(g)
            require(max(g[i][i] for i in range(9)) < 5*scale)
            grams.append(g)
        require(len(grams) == 9)
        worst = 0
        count = 0
        for a in product(range(3), repeat=8):
            kept = {(x, y) for x, y in edges if (a[x], a[y]) in rule}
            if any(kept.issuperset(f) for f in faces):
                continue
            count += 1
            cost = scale*len(kept)
            for x, y in edges:
                i, j = [3*a[y ^ t] + a[x ^ t] for t in step if t != (x ^ y)]
                cost += 2*grams[3*a[x] + a[y]][i][j]
            worst = max(worst, cost)
        require(worst*1000 < 507*12*scale)
        print(name, count, "legal assignments, upper", worst, "/", 12*scale)


def main():
    check_paths()
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    weights = data["mass"]
    require(len(weights) == 550 and all(type(x) is int and x > 0 for x in weights))
    dual, primal = {}, {}
    for s in ROOTS:
        rows = {int(k): v for k, v in data["dual"][s].items()}
        keys = sorted(rows)
        dual[s] = {k: {} for k in keys}
        primal[s] = {k: Counter() for k in keys}
        for i, k in enumerate(keys):
            for j, v in zip(keys[:i+1], rows[k], strict=True):
                require(type(v) is int)
                dual[s][k][j] = dual[s][j][k] = v
        positive(dual[s])
        require(max(dual[s][k][k] for k in keys) < (39 if s == "-" else 1040)*UNIT)

    total = 0
    worst = 0
    scale = 768*UNIT
    for a, w in zip(representatives(), weights, strict=True):
        edges = sum(a[i] != a[j] for i, j in EDGES)
        total += w*edges
        cost = scale*edges
        for (s, i, j), m in counts(a).items():
            cost += dual[s][i][j]*m
            primal[s][i][j] += w*m
        worst = max(worst, cost)
    require(worst*10**6 < 515044*32*scale)
    require(total*10**6 > 515040*32*sum(weights))
    for s in ROOTS:
        positive(primal[s])
    print("550 orbits, five positive definite matrices on each side")
    print("lower", total, "/", 32*sum(weights))
    print("upper", worst, "/", 32*scale)


if __name__ == "__main__":
    main()
