"""Finite test for a missing power, with rows of a directed graph stored as integers."""

from functools import lru_cache
from itertools import combinations


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def extend(rows, mask):
    result = 0
    for i in bits(mask):
        result |= rows[i]
    return result


def returns(rows):
    """Bit k of row i means a closed walk of length k at vertex i."""
    answer = []
    for i in range(len(rows)):
        v = 1 << i
        reach = v
        mask = 0
        for k in range(1, 2*len(rows)+1):
            reach = extend(rows, reach)
            if v & reach:
                mask |= 1 << k
        answer.append(mask)
    return answer


def closure(lengths, stop):
    result = 1
    for k in bits(lengths & ~1):
        if not (result >> k & 1):
            while k <= stop:
                result |= result << k
                k *= 2
    return result & ((2 << stop)-1)


def cost(monoid, stop):
    # Place a positive sample just after the finite prefix.
    last, total = 0, 0
    for k in bits((monoid & ~1) | (1 << (stop+1))):
        total += 2*((k-last)//2)
        last = k
    return total


def cycles(rows):
    """For each vertex give the masks of simple cycles through it."""
    n = len(rows)
    out = [set() for _ in rows]
    for root in range(n):
        bigger = (1 << n)-(2 << root)

        def visit(x, mask):
            if rows[x] >> root & 1:
                for i in bits(mask):
                    out[i].add(mask)
            for i in bits(rows[x] & bigger & ~mask):
                visit(i, mask | (1 << i))

        visit(root, 1 << root)
    return out


def obstruction(rows):
    """Exclude all strongly connected GDN subgraphs of rank at least two."""
    n = len(rows)
    stop = 2*n
    hits = returns(rows)
    # If the monoid of visits outside B misses enough lengths, det A[B] > 0.
    forced = {0}
    monoids = {1}
    for hit in sorted(set(hits)):
        monoids |= {closure(m | hit, stop) for m in monoids}
    for m in sorted(monoids):
        if m == 1 or m & 2:
            continue
        B = sum(1 << i for i, h in enumerate(hits) if h & ~m)
        extra = cost(m, stop) - B.bit_count()
        if extra > 0:
            return "gaps"
        if extra == 0:
            forced.add(B)

    # Exactly two possible loops force a positive minor on their vertices.
    loops = sum(1 << i for i, row in enumerate(rows) if row >> i & 1)
    if loops.bit_count() == 2:
        forced.add(loops)
    through = cycles(rows)
    POS, NEG = 1, 2

    def options(B, k, i):
        """Possible strict signs from the expansion of e_k(B) at i."""
        result = signs(B ^ (1 << i), k)
        for cycle in through[i]:
            length = cycle.bit_count()
            if cycle & B != cycle or length > k:
                continue
            sign = signs(B ^ cycle, k-length)
            if length % 2 == 0:
                sign = ((sign & POS) << 1) | ((sign & NEG) >> 1)
            result |= sign
        return result

    @lru_cache(None)
    def signs(B, k):
        if k == 0:
            return POS
        if k > B.bit_count():
            return 0
        if k == 1:
            return POS if B & loops else 0
        if k == 2 and B & loops == loops:
            return POS
        if k == B.bit_count() and B in forced:
            return POS
        result = POS | NEG
        for i in bits(B):
            result &= options(B, k, i)
            if not result:
                break
        return result

    for B in sorted(forced):
        if any(not (options(B, B.bit_count(), i) & POS) for i in bits(B)):
            return "determinant"

    universe = (1 << n)-1

    # An exclusive cycle contributes all top coefficients.
    for C in set().union(*through):
        exclusive = sum(through[i] == {C} for i in bits(C))
        if exclusive < 2:
            continue
        B = universe ^ C
        H = 1
        for i in bits(C):
            H = closure(H | hits[i], stop)
        gap = cost(H, stop) + C.bit_count()
        if gap <= n-exclusive:
            continue
        for k in range(n-exclusive+1, gap+1):
            wanted = POS if C.bit_count() % 2 else NEG
            if not (signs(B, k-C.bit_count()) & wanted):
                return "exclusive"
    return None


class Formula:
    def __init__(self):
        self.nvar = 0
        self.clauses = []
        self.cache = {}
        self.true = self.fresh()
        self.add(self.true)

    def fresh(self):
        self.nvar += 1
        return self.nvar

    def add(self, *literals):
        self.clauses.append(list(literals))

    def either(self, *literals):
        if self.true in literals:
            return self.true
        key = tuple(sorted(set(literals) - {-self.true}))
        if not key:
            return -self.true
        if len(key) == 1:
            return key[0]
        if key not in self.cache:
            var = self.cache[key] = self.fresh()
            for x in key:
                self.add(var, -x)
            self.add(-var, *key)
        return self.cache[key]

    def both(self, *literals):
        return -self.either(*(-i for i in literals))

    def threshold(self, literals, count):
        t = [self.true] + [-self.true]*count
        for v in literals:
            for i in range(count, 0, -1):
                t[i] = self.either(t[i], self.both(v, t[i-1]))
        return t[-1]


def candidate(n):
    f = Formula()
    add, either, both, yes = f.add, f.either, f.both, f.true
    I = range(n)
    h = (n-1)//2
    L = n-1+h
    edges = [[f.fresh() for j in I] for i in I]
    target = [f.fresh() for i in I]
    add(*target)
    for x, y in combinations(target, 2):
        add(-x, -y)
    loops = [edges[i][i] for i in I]
    add(f.threshold(loops, 2))

    def step(row, matrix):
        return [either(*(both(row[i], matrix[i][j]) for i in I)) for j in I]

    def walks(initial, matrix):
        w = [initial]
        for k in range(L):
            w.append(step(w[-1], matrix))
        balls = [initial]
        for k in range(1, n):
            balls.append([either(x, y) for x, y in zip(balls[-1], w[k])])
        for x in balls[-1]:
            add(x)
        for column in zip(*w):
            # An alternating subsequence of h+1 positive samples ending
            # with the parity of L must survive the spectral zero count.
            t = [yes] + [-yes]*(h+1)
            for k, x in enumerate(column):
                for r in range(h+1, 0, -1):
                    if (k + h+1-r - L) % 2 == 0:
                        t[r] = either(t[r], both(t[r-1], x))
            add(t[-1])
        return w, balls

    source = [yes] + [-yes]*(n-1)
    reverse = list(zip(*edges))
    w, a = walks(source, edges)
    z, b = walks(target, reverse)
    for i in I:
        for k in range(L+1):
            add(-w[k][i], -z[L-k][i])
    reach = source
    for k in range(1, n):
        reach = [either(x, y) for x, y in zip(reach, step(reach, reverse))]
    for x in reach:
        add(x)

    # Order by the source distance, then by the distance to the target.
    for row in a:
        for i in range(n-1):
            add(-row[i+1], row[i])
    for i in range(n-1):
        tie = both(*(either(-row[i], row[i+1]) for row in a))
        for row in b:
            add(-tie, -row[i+1], row[i])

    # Use transpose symmetry. Source eccentricity is at least ceil((L+1)/2).
    radius = (L+2)//2
    add(-a[radius-1][-1])
    for k in range(radius, n-1):
        for i in I:
            add(-a[k][-1], b[k][i])
    slack = n-1-radius
    for i in I:
        add(a[i][i])
        if i > slack:
            add(-a[i-slack-1][i])
        for j in range(i+slack+2, n):
            add(-edges[i][j])
    add(*(both(target[j], a[2*n-3-L][j]) for j in I))

    # A loop cannot lie on a route of length at most L. The short-cycle
    # bounds impose further restrictions on the two distance labels.
    triangles = [[] for i in I]
    for i, j, k in combinations(I, 3):
        tri = either(both(edges[i][j], edges[j][k], edges[k][i]),
                     both(edges[i][k], edges[k][j], edges[j][i]))
        for v in (i, j, k):
            triangles[v].append(tri)
    has_triangle = [either(*ts) for ts in triangles]
    add(f.threshold(loops, 3), *has_triangle)
    for i in I:
        for k in range(h, n):
            add(-a[k][i], -b[L-k][i], -loops[i])
        for j in I:
            if i != j:
                add(-edges[i][j], -edges[j][i], -a[h][i])
                add(-edges[i][j], -edges[j][i], -b[h][i])
        for x, y in ((a, b), (b, a)):
            add(-has_triangle[i], -x[0][i])
            for k in range(1, (n-1)//2+1):
                add(-has_triangle[i], -x[k][i], y[2*k-1][i])
    return f, edges, target


def outside(edges, rows):
    return [x for row, mask in zip(edges, rows)
            for i, x in enumerate(row) if not (mask >> i & 1)]
