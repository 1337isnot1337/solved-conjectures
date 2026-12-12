"""Finite checks for exact coverage. Python 3, standard library only."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from random import Random


def require(test):
    if not test:
        raise ArithmeticError("failed a finite check")


def whole_block():
    # One bucket, two edges per sum. Here one position variable suffices.
    edges = {(14, 0): (1, 13), (14, 1): (3, 11),
             (15, 0): (6, 9), (15, 1): (7, 8)}
    count = 0
    for p in (19, 31, 61):
        a, c, d = p, p + 6, p + 12
        P = a*c*d
        q = 1 + isqrt((d-1)//2)
        H = 12
        forward = set()
        slots = set()
        for (s, slot), (v, w) in edges.items():
            require(v+w == s)
            left = {v*P + t*(P//c) + r*(P//a - P//d)
                    for t, r in product(range(-H, p+H+1), range(q))}
            right = {w*P + t*(P//d) + (slot*q*q+q*r)*(P//a-P//d)
                     for t, r in product(range(-H, p+H+1), range(q))}
            forward.update(x+y for x, y in product(left, right))
        ia, ic = pow(P//a, -1, a), pow(P//c, -1, c)
        for S in range(15*P, 16*P):
            require(S in forward)
            z, u = S*ia % a, S*ic % c
            l, rem = divmod(z, q*q)
            rw, rv = divmod(rem, q)
            s = (S - u*(P//c))//P
            slots.add((s, l))
            v, w = edges[s, l]
            tw, excess = divmod(S-s*P-u*(P//c)-z*(P//a-P//d), P//d)
            require(not excess and -H <= tw <= p+H and 0 <= u <= p+H)
            x = v*P + u*(P//c) + rv*(P//a-P//d)
            y = w*P + tw*(P//d) + (l*q*q+q*rw)*(P//a-P//d)
            require(x+y == S)
            count += 1
        require(slots == set(edges))
    return count


# Rational elimination and row conventions as in the sumset decoder.
def inverse(a):
    n = len(a)
    u = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(n)]
         for i, row in enumerate(a)]
    det = 1
    for k in range(n):
        pivot = next((i for i in range(k, n) if u[i][k]), None)
        if pivot is None:
            return 0, None
        if k != pivot:
            det = -det
            u[k], u[pivot] = u[pivot], u[k]
        d = u[k][k]
        det *= d
        u[k] = [v / d for v in u[k]]
        for i in range(n):
            if i != k:
                u[i] = [x - y * u[i][k] for x, y in zip(u[i], u[k])]
    require(det.denominator == 1)
    return abs(int(det)), [row[n:] for row in u]


def times(a, x):
    return [sum(v * z for v, z in zip(row, x)) for row in a]


def several_buckets():
    rng = Random(791)
    marks = (1, 13, 3, 11, 6, 9, 7, 8, 4, 12,
             0, 5, 2, 2, 1, 3, 10, 15, 11, 13, 17, 7)
    edges = ((0, 1), (2, 3), (4, 5), (6, 7), (0, 8), (1, 9),
             (10, 11), (12, 13), (14, 15), (16, 17), (18, 19), (20, 21))
    domain = [4, 12, 24]
    good = [5, 15, 25]
    incident = [{} for _ in marks]
    lookup = {}
    for a, b in edges:
        s = marks[a] + marks[b]
        i = domain.index(s - s % 4)
        slot = int((s, 0) in lookup)
        require((s, slot) not in lookup)
        lookup[s, slot] = (a, b)
        for k, v in enumerate((a, b)):
            require(i not in incident[v])
            incident[v][i] = (k, slot)
    for a, b in edges:
        require(len(incident[a].keys() & incident[b].keys()) == 1)
    for m, shift, slot in product(good, range(2), range(2)):
        require((m-shift, slot) in lookup)

    # No padding is necessary for this graph. We check every determinant.
    for _ in range(100):
        mats = []
        for iv in incident:
            mat = [[rng.randrange(-4, 5) for _ in range(3)] for _ in range(6)]
            for i, (k, _) in iv.items():
                mat[2*i] = [0, 0, 0]
                mat[2*i+1] = [1-k, 0, 0]
            mat.append([x - sum(col) for x, col in zip([1, 0, 0], zip(*mat))])
            mats.append(mat)
        systems = {}
        for a, b in edges:
            i, = incident[a].keys() & incident[b].keys()
            rows = [j for j in range(7) if j != 2*i]
            mat = [mats[a][j] + mats[b][j] for j in rows]
            det, inv = inverse(mat)
            if not det:
                break
            systems[a, b] = rows, mat, det, inv
        if len(systems) == len(edges):
            break
    require(len(systems) == len(edges))
    require(any(r[2] > 1 for r in systems.values()))

    D = lcm(5040, *(row[2] for row in systems.values()))
    p = 10**8 * D + 1
    mod = [p + j * D for j in range(7)]
    P = prod(mod)
    require(all(gcd(m, n) == 1 for m, n in combinations(mod, 2)))
    q = 1 + isqrt((max(mod)-1)//2)
    margin = 10**5 * D
    require(2 * margin < p)
    kernels = {}
    for edge, (rows, mat, _, inv) in systems.items():
        kernel = [times(inv, [mod[j] * x for j, x in zip(rows, col)])
                  for col in zip(*mat)]
        require(all(x.denominator == 1 for row in kernel for x in row))
        kernel = [list(map(int, row)) for row in zip(*kernel)]
        for i, row in enumerate(kernel):
            require(sum(abs(x - p * (j == i)) for j, x in enumerate(row)) < margin)
        kernels[edge] = kernel

    def offsets(v, r):
        out = [0] * 7
        for i, (k, slot) in incident[v].items():
            out[2*i] = slot * q*q + q*r if k else r
        out[6] = -sum(out)
        return out

    def encode(v, x, r):
        y = [s+t for s, t in zip(times(mats[v], x), offsets(v, r))]
        require(sum(y) == x[0])
        return marks[v]*P + sum(P//m*u for m, u in zip(mod, y))

    seen = set()
    outside = set()
    count = 0
    for i, m in enumerate(good):
        slot, pos = 2*i, 2*i+1
        tests = [m*P+r for r in (0, 1, 2, P-2, P-1)]
        tests += [m*P+rng.randrange(P) for _ in range(150)]
        for z, u in product((0, 1, q*q-1, q*q, mod[slot]-1),
                            (0, 1, mod[pos]-1)):
            target = (z*(P//mod[slot]) + u*(P//mod[pos])) % P
            tests.append(m*P+target)
        # Force the position fraction to coincide with S/P modulo 1
        # and also to be just above that fractional part.
        for u in (1, mod[pos]-1):
            tests.extend(m*P+u*(P//mod[pos])+r for r in (-1, 0, 1))
        for S in tests:
            obs = [S*pow(P//n, -1, n) % n for n in mod]
            l, rem = divmod(obs[slot], q*q)
            rw, rv = divmod(rem, q)
            u = Fraction(obs[pos], mod[pos])
            s = (Fraction(S, P)-u)//1
            a, b = lookup[s, l]
            seen.add((a, b))
            off = [x+y for x, y in zip(offsets(a, rv), offsets(b, rw))]
            require(off[slot] == obs[slot] and not off[pos] and not sum(off))
            e = sum(Fraction(x, n) for x, n in zip(off, mod))
            rows, _, det, inv = systems[a, b]
            # 1-mod[j] is divisible by det and congruent to 1 modulo mod[j].
            lift = [(obs[j]-off[j])*(1-mod[j]) for j in rows]
            require(all(x % det == 0 for x in lift))
            y = times(inv, [Fraction(x, mod[j]) for x, j in zip(lift, rows)])
            y = [x % 1 for x in y]
            require(y[0] == u)
            right = Fraction(S, P)-s-u-e
            require(right % 1 == y[3])
            y[3] = right
            if not 0 <= right < 1:
                outside.add(i)
            X = times(kernels[a, b], y)
            require(all(x.denominator == 1 and -margin <= x <= p+margin
                        for x in X))
            X = list(map(int, X))
            require(encode(a, X[:3], rv)+encode(b, X[3:], rw) == S)
            count += 1
    require(seen == set(edges) and outside)
    return count


def repair():
    count = 0
    for P in range(1, 42):
        for mask in range(1, 64):
            missing = [i for i in range(6) if mask & (1 << i)]
            k = len(missing)
            h = 1 + isqrt(k*P-1)
            A = set(range(h))
            for i in missing:
                A.update(range(i*P, (i+1)*P, h))
            require(len(A) <= isqrt(4*k*P)+k+1)
            for tail in {0, P//2, P-1}:
                N = 5*P + tail
                kept = [x for x in A if x <= N]
                sums = {x+y for x, y in product(kept, repeat=2)}
                for i in missing:
                    require(all(s in sums for s in range(i*P, min((i+1)*P, N+1))))
                    count += 1
    return count


if __name__ == "__main__":
    print("whole-block targets, forward and backward", whole_block())
    print("coupled bucket targets", several_buckets())
    print("repaired blocks after truncation", repair())
