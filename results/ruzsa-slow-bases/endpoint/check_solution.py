"""Finite checks of the new steps in the proof at Ruzsa's specified rate."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt
from random import Random


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


def grid(x, scale):
    """Use integers in units of L/(4n), with exact rational comparisons."""
    n = len(x)
    # The proof uses one shift for the whole vector and block length n0.
    n0 = isqrt(n)
    require(n == n0*n0)
    def count(k):
        return sum(min(t, scale*n0-t) <= scale
                   for a in x for t in [(4*n0*a-k*scale) % (scale*n0)])
    bad, shift = min((count(k), k) for k in range(n0))
    require(bad <= 3*n0)
    return shift, tuple(((4*n0*a-shift*scale)//(scale*n0)) % 8 for a in x)


def grids():
    rng = Random(1533)
    hits = 0
    for i in range(256):
        n = 9
        a = [rng.randrange(512) for _ in range(n*n)]
        width = 1 << rng.randrange(1, 9)
        b = [v+rng.randint(-width, width) if rng.randrange(4) else v for v in a]
        b[-1] = a[-1]+width
        k, x = grid(a, width)
        l, y = grid(b, width)
        # Also check using the first shift even if the two choices differ.
        w = tuple(((4*n*v-k*width)//(width*n)) % 8 for v in b)
        dist = sum(u != v for u, v in zip(x, w))
        large = sum(4*n*abs(u-v) >= width for u, v in zip(a, b))
        require(x[-1] != w[-1] and dist <= large+3*n)
        if l == k:
            require(y == w)
            hits += 1
    require(hits > 0)
    return hits


def score(x, scale, h):
    n = len(x)
    p = 8*(n+1)*scale
    for j in range(n+1):
        y = [(u-8*j*scale) % p for u in x]
        if all(min(a, p-a) > 2*scale for a in y):
            norm = sum(a*a for a in y)
            return (j, 128*h*n*n*norm//(scale*scale)), norm
    raise AssertionError("missing safe cut")


def cuts():
    checked = changed_cut = strict = equal = 0
    # Reflecting the first and second coordinates gives many instances
    # with both inner scores equal and both outer scores equal.
    for a, b in combinations(range(1, 8), 2):
        for t in (1, 2, 3):
            for scale in (1 << (2*b*t-1).bit_length(), 256):
                for c in range(0, 9*scale+1, max(1, scale//7)):
                    for v in ((t, -t), (t, 0), (t, t), (0, 0)):
                        points = [(c+r*v[0], c+r*v[1]) for r in (-b, -a, a, b)]
                        z = [score(x, scale, 7) for x in points]
                        checked += 1
                        if z[0][0] != z[3][0] or z[1][0] != z[2][0]:
                            continue
                        outer, inner = z[0][0], z[1][0]
                        require(inner <= outer)
                        if outer[0] == inner[0]:
                            diff = z[0][1]+z[3][1]-z[1][1]-z[2][1]
                            require(diff == 2*(b*b-a*a)*sum(u*u for u in v))
                        else:
                            changed_cut += 1
                        if 8*max(abs(2*b*u) for u in v) >= scale:
                            require(inner < outer)
                        if inner < outer:
                            strict += 1
                            require(any(v))
                        else:
                            equal += 1
    require(changed_cut and strict and equal)
    return checked, changed_cut, strict, equal


def character(a, p):
    v = pow(a % p, (p-1)//2, p)
    return -1 if v == p-1 else v


def plane(p, s):
    labels = range(1, s+1)
    inv = {u: pow(u, -1, p) for u in labels}
    counts = Counter()
    double = 0
    for u, v in product(labels, repeat=2):
        pre = defaultdict(list)
        for x, y in product(range(p), repeat=2):
            pair = (x*inv[u] % p, y*inv[v] % p)
            target = (x+y) % p, (x*pair[0]+y*pair[1]) % p
            pre[target].append(pair)
            if x and y:
                counts[target] += 1
        for a, b in product(range(p), repeat=2):
            roots = pre.get((a, b), ())
            expected = 1 + character(u*v, p)*character((u+v)*b-a*a, p)
            require(len(roots) == expected)
            if u != v and len(roots) == 2:
                (x, y), (xx, yy) = roots
                require((x+xx-y-yy) % p == 0 and x != xx)
                require((u*(x-xx)+v*(y-yy)) % p == 0)
                c = (x+xx)*pow(2, -1, p) % p
                step = (x-xx)*pow(2*v, -1, p) % p
                require((c+v*step) % p == x and (c-u*step) % p == y)
                double += 1
    bound = sum(abs(sum(character(u*(r-u), p) for u in labels if r-u in labels))
                for r in range(2, 2*s+1))
    require(counts[0, 0] == 0)
    for t in product(range(p), repeat=2):
        if t != (0, 0):
            require(-bound-2*s <= counts[t]-s*s <= bound)
    require(double)
    return double


def square_classes():
    # For primitive representations of R^2, check the determinant and
    # slope bounds, including even R and the D=1 perpendicular case.
    total = 0
    for d in range(1, 31):
        if any(d % (n*n) == 0 for n in range(2, isqrt(d)+1)):
            continue
        for r in range(2, 51):
            roots = defaultdict(set)
            for y in range(-r, r+1):
                t = r*r-d*y*y
                if t < 0 or isqrt(t)**2 != t:
                    continue
                for x in {isqrt(t), -isqrt(t)}:
                    if gcd(x, y) != 1:
                        continue
                    require(gcd(d*y, r) == 1)
                    k = x*pow(y, -1, r*r) % (r*r)
                    require((k*k+d) % (r*r) == 0)
                    for u, v in roots[k]:
                        require(abs(x*v-y*u) in (0, r*r))
                    roots[k].add((x, y))
                    total += 1
            require(all(len(a) <= 4 for a in roots.values()))
    return total


if __name__ == "__main__":
    print("Common optimal grid choices in 256 tests", grids())
    print("Block tests, changed cuts, strict and tied scores", cuts())
    print("Two-root patterns", sum(plane(p, 5) for p in (11, 13, 17, 19, 23)))
    print("Primitive representations", square_classes())
