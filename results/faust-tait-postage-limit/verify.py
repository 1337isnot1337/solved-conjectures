"""Exact finite tests for fixed-order postage stamps. Python standard library."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, count, product
from math import gcd, isqrt, lcm, prod
from random import Random


def require(ok):
    if not ok:
        raise ArithmeticError("a finite check failed")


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


def kernel_matrix(W, mod, inv):
    cols = [times(inv, [m*t for m, t in zip(mod, col)]) for col in zip(*W)]
    require(all(x.denominator == 1 for col in cols for x in col))
    return [list(map(int, row)) for row in zip(*cols)]


def fractions_of_solution(inv, mod, rhs, det):
    # W X = lift.  Choose each lift congruent to its observation, and a
    # multiple of det except where the inverse column itself is integral.
    lift = []
    for j, (m, r) in enumerate(zip(mod, rhs)):
        if all(row[j].denominator == 1 for row in inv):
            lift.append(r % m)
        else:
            require(m % det == 1 % det)
            lift.append((r % m)*(1-m))
    require(all(x.denominator == 1 for x in times(inv, lift)))
    return [x % 1 for x in times(inv, [Fraction(r, m) for r, m in zip(lift, mod)])]


def prime_factors(n):
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        yield n


def prime_list(length):
    primes = []
    for p in count(60*2*10**6+1, 60):
        if next(prime_factors(p)) == p:
            primes.append(p)
            if len(primes) == length:
                return primes


@lru_cache(None)
def generator(p):
    factors = list(prime_factors(p-1))
    return next(g for g in count(2)
                if all(pow(g, (p-1)//d, p) != 1 for d in factors))


@lru_cache(None)
def babies(p):
    g = generator(p)
    step = 1+isqrt(p-1)
    return {pow(g, j, p): j for j in range(step)}, step, pow(g, -step, p)


def logarithm(z, p):
    table, step, factor = babies(p)
    x = z % p
    for i in range(step+1):
        if x in table:
            y = (i*step + table[x]) % (p-1)
            require(pow(generator(p), y, p) == z % p)
            return y
        x = x*factor % p
    raise ArithmeticError("zero has no logarithm")


@lru_cache(None)
def linear_system(rows, mod):
    det, inv = inverse(rows)
    require(det and all(gcd(x, y) == 1 for x, y in combinations(mod, 2)))
    if all(x == 1 for x in rows[0]):
        require(all(v[0].denominator == 1 for v in inv))
    kernel = kernel_matrix(rows, mod, inv)
    for i, row in enumerate(kernel):
        require(sum(abs(x - mod[0]*(i == j)) for j, x in enumerate(row)) < 10**6)
    return det, inv, kernel


def digits(rows, mod, observed):
    det, inv, kernel = linear_system(tuple(map(tuple, rows)), tuple(mod))
    y = fractions_of_solution(inv, mod, observed, det)
    x = times(kernel, y)
    require(all(v.denominator == 1 and 10**6 < v < mod[0]-10**6 for v in x))
    require(all((v-u) % m == 0 for v, u, m in zip(times(rows, x), observed, mod)))
    return list(map(int, x))


def check_digits():
    # Three summands, labels 0,1 special, ordinary labels 2,3,4.
    ordinary = (2, 3, 4)
    pairs = list(combinations(ordinary, 2))
    zeros = [z for z in pairs for _ in range(2)] + [pairs[0]]
    D = len(zeros)
    primes = prime_list(2*D)
    p, q = primes[:D], primes[D:]
    r = [x-1 for x in p]
    R = prod(r)
    require(all(gcd(R, x) == 1 for x in primes))
    # Nodes 4,5,6 have the required divisibility for h=3.
    nodes, b = [], []
    for c in zeros:
        i, j = c
        k, = set(ordinary)-set(c)
        a = {i: 4, j: 5, k: 6}
        nodes.append(a)
        b.append({l: (a[l]-4)*(a[l]-5) for l in ordinary})

    def last(i, j, x):
        if i == 0:
            return pow(generator(p[j]), x[j], p[j])
        if i == 1:
            return -pow(generator(p[j]), r[j]-1-x[j], p[j])
        return b[j-1][i]*x[j-1]

    def encode(i, x):
        return [sum(x[j]*prod(r[:j]) for j in range(D)) % R] + [
            nodes[j].get(i, 0)*x[j] % q[j] for j in range(D)] + [
            last(i, j, x) % p[j] for j in range(D)]

    def decode(labels, obs, incoming):
        first, *rest = obs
        powers, extra = rest[:D], rest[D:]
        z = []
        u = (first + incoming) % R
        for radix in r:
            u, v = divmod(u, radix)
            z.append(v)
        x = {i: [None]*D for i in labels}
        reg = [i for i in labels if i in ordinary]
        special = [i for i in labels if i not in ordinary]

        def carry_after(j, c):
            total = c + sum(x[i][j] for i in labels)
            e, observed = divmod(total, r[j])
            require(observed == z[j] and 0 <= e <= 2)
            return e

        e = incoming
        if not special:
            for j in range(D):
                n = (j+1) % D
                vals = digits([[1]*3, [nodes[j][i] for i in reg],
                               [b[j][i] for i in reg]],
                              [r[j], q[j], p[n]],
                              [z[j]-e, powers[j], extra[n]])
                for i, t in zip(reg, vals):
                    x[i][j] = t
                e = carry_after(j, e)
        elif len(special) == 2:
            i, = reg
            for j in range(D):
                x[i][j], = digits([[nodes[j][i]]], [q[j]], [powers[j]])
            for j in range(D):
                s = (z[j]-e-x[i][j]) % r[j]
                factor = 1-pow(generator(p[j]), r[j]-1-s, p[j])
                require(factor % p[j] != 0)
                val = (extra[j]-last(i, j, x[i]))*pow(factor, -1, p[j])
                x[0][j] = logarithm(val, p[j])
                x[1][j] = (s-x[0][j]) % r[j]
                e = carry_after(j, e)
        else:
            i, = special
            a = zeros.index(tuple(reg))+1

            def special_digit(j):
                u = extra[j]
                for k in reg:
                    if b[j-1][k]:
                        u -= last(k, j, x[k])
                x[i][j] = (logarithm(u, p[j]) if i == 0 else
                           r[j]-1-logarithm(-u, p[j]))

            def step(j, c):
                special_digit(j)
                vals = digits([[1, 1], [nodes[j][l] for l in reg]],
                              [r[j], q[j]], [z[j]-c-x[i][j], powers[j]])
                for l, y in zip(reg, vals):
                    x[l][j] = y
                return carry_after(j, c)

            possible = {step(a, c) for c in range(3)}
            require(len(possible) == 1)
            f, = possible
            for j in range(a+1, D):
                f = step(j, f)
            for j in range(a):
                e = step(j, e)
            require(step(a, e) in possible)
            e = f
        return x, e

    rng = Random(1642)
    counts = [0]*3
    wraps = set()
    flipped = 0
    for labels in combinations(range(5), 3):
        for rep, incoming in product(range(4), range(3)):
            x = {i: [rng.randrange(3*10**6, t-3*10**6) for t in r] for i in labels}
            if rep < 2:
                for i in labels:
                    for j, t in enumerate(r):
                        a = rng.randrange(4*10**6, 7*10**6)
                        x[i][j] = a if (rep+j) % 2 else t-1-a
            words = [encode(i, x[i]) for i in labels]
            obs = [sum(values) % m for values, m in zip(zip(*words), [R]+q+p)]
            decoded, e = decode(labels, obs, incoming)
            require(decoded == x and e == (sum(w[0] for w in words)+incoming)//R)
            counts[sum(i < 2 for i in labels)] += 1
            wraps.add(e)
            if 0 in labels and 1 in labels:
                a = [r[j]-1-x[1][j] for j in range(D)]
                z = [r[j]-1-x[0][j] for j in range(D)]
                alt = [encode(0, a), encode(1, z)]
                for t, m in enumerate([R]+q+p):
                    require((alt[0][t]-alt[1][t]-words[0][t]+words[1][t]) % m == 0)
                flipped += 1
    require(wraps == {0, 1, 2})
    return counts, flipped


def simultaneous():
    # h=3, three pairs of columns with a common direction.
    columns = [(1, x, x*x) for x in (-1, 1, -2, 2, -3, 3)]
    require(all(inverse(W)[0] for W in combinations(columns, 3)))
    r = 7
    groups = [[tuple(a*x+b*y for x, y in zip(columns[j], columns[j+1]))
               for a, b in product(range(r), repeat=2)] for j in (0, 2, 4)]
    out = {tuple(a-b for a, b in zip(x+y, z+z))
           for x, y, z in product(*groups)}
    require(len(out) < r**6)
    return r**6, len(out)


def whole_block():
    # h=3. One occupied bucket, positions and global row directly give
    # the three first coordinates. Coprime moduli suffice for this instance.
    p, c, f, slot = 7, 13, 19, 25
    P = p*c*f*slot
    g, q = 4, 2
    require(g*q**3 >= slot)
    H = 24
    covered = set()
    for target in range(8*P, 9*P):
        obs = [target*pow(P//m, -1, m) % m for m in (c, f, slot)]
        x, y, z = obs
        l, scalar = divmod(z, q**3)
        require(0 <= l < g)
        s = (target - x*(P//c)-y*(P//f))//P
        require(6 <= s <= 8)
        covered.add((s, l))
        w, remainder = divmod(target-s*P-x*(P//c)-y*(P//f)
                              -z*(P//slot-P//p), P//p)
        require(remainder == 0 and all(-H <= t <= p+H for t in (x, y, w)))
        offsets = [scalar % q, (scalar//q % q)*q, l*q**3+q*q*(scalar//(q*q))]
        # Each coarse edge has marks 1,2,s-3 on its own three vertices.
        values = [P + x*(P//c), 2*P + y*(P//f), (s-3)*P + w*(P//p)]
        require(sum(v + r*(P//slot-P//p) for v, r in zip(values, offsets)) == target)
    require(len(covered) == 3*g)
    return P


def multi_bucket():
    # h=3. Three buckets of width 5, three coarse sums and two slots each.
    # The first two vertices have two different additional incidences.
    rng = Random(16421642)
    starts = [10, 20, 30]
    vertices = []
    incidence = []
    lookup = {}

    def new(mark):
        vertices.append(mark)
        incidence.append({})
        return len(vertices)-1

    for i, b in enumerate(starts):
        for s, slot in product(range(b, b+3), range(2)):
            if i == 1 and s == b and slot == 0:
                edge = (new(4), 0, new(s-4-vertices[0]))
            elif i == 2 and s == b and slot == 0:
                edge = (new(5), new(s-5-vertices[1]), 1)
            else:
                edge = (new(1), new(2), new(s-3))
            require(sum(vertices[v] for v in edge) == s)
            for pos, v in enumerate(edge):
                require(i not in incidence[v])
                incidence[v][i] = (pos, slot)
            lookup[s, slot] = edge

    # Small example with enough rows without padding. Test every determinant.
    for attempt in range(100):
        matrices = []
        for iv in incidence:
            U = [[rng.randrange(-3, 4) for _ in range(3)] for j in range(9)]
            for i, (pos, _) in iv.items():
                U[3*i:3*i+3] = [[0, 0, 0], [int(pos == 0), 0, 0],
                                 [int(pos == 1), 0, 0]]
            U.append([x-sum(col) for x, col in zip([1, 0, 0], zip(*U))])
            matrices.append(U)
        systems = {}
        for edge in lookup.values():
            i, = set.intersection(*(set(incidence[v]) for v in edge))
            rows = [j for j in range(10) if j != 3*i]
            W = [sum((matrices[v][j] for v in edge), []) for j in rows]
            det, inv = inverse(W)
            if not det:
                break
            systems[edge] = rows, W, det, inv
        if len(systems) == len(lookup):
            break
    require(len(systems) == len(lookup))
    D = lcm(3628800, *(v[2] for v in systems.values()))
    p = D*10**9+1
    mod = [p+i*D for i in range(10)]
    P = prod(mod)
    require(all(gcd(x, y) == 1 for x, y in combinations(mod, 2)))
    q = ceil_root((mod[-1]+1)//2, 3)
    require(2*(q-1)**3 < mod[-1] <= 2*q**3)
    kernels = {}
    for edge, (rows, W, det, inv) in systems.items():
        kernels[edge] = kernel_matrix(W, [mod[j] for j in rows], inv)
    max_J = max(sum(abs(x-p*(i == j)) for j, x in enumerate(row))
                for kernel in kernels.values() for i, row in enumerate(kernel))
    H = 2*max_J + 500*D
    require(2*H < p)

    def offsets(v, digit):
        O = [0]*10
        for i, (j, slot) in incidence[v].items():
            O[3*i] = q**j*digit + (slot*q**3 if j == 2 else 0)
        O[9] = -sum(O)
        return O

    def point(v, x, digit):
        O = offsets(v, digit)
        z = [s+t for s, t in zip(O, times(matrices[v], x))]
        require(sum(z) == x[0])
        return vertices[v]*P + sum(u*(P//m) for u, m in zip(z, mod))

    total = 0
    outside = 0
    hit = set()
    for i, b in enumerate(starts):
        a, c, f = 3*i, 3*i+1, 3*i+2
        lower = (b+2)*P
        tests = [lower+r for r in (0, 1, 2, P-2, P-1)]
        tests += [lower+rng.randrange(P) for _ in range(54)]
        for z, u, w in product([0, 1, q**3-1, q**3, mod[a]-1],
                               [0, 1, mod[c]-1], [0, 1, mod[f]-1]):
            tests.append(lower + (z*(P//mod[a])+u*(P//mod[c])+w*(P//mod[f])) % P)
        for u, w, delta in product([1, mod[c]-1], [1, mod[f]-1], (-1, 0, 1)):
            tests.append(lower+(u*(P//mod[c])+w*(P//mod[f])+delta) % P)
        # For the edge at sum b+2 only the chosen slot contributes.
        # Force a negative last coordinate by selecting the global residue
        # one below the negative offset in that row.
        z = mod[a]-1
        tests.append(lower+(z*(P//mod[a])+(mod[9]-z-1)*(P//mod[9])) % P)
        for S in tests:
            obs = [S*pow(P//m, -1, m) % m for m in mod]
            slot, z = divmod(obs[a], q**3)
            scalar = [(z//q**j) % q for j in range(3)]
            u, w = Fraction(obs[c], mod[c]), Fraction(obs[f], mod[f])
            s = (Fraction(S, P)-u-w)//1
            edge = lookup[s, slot]
            hit.add(edge)
            O = list(map(sum, zip(*(offsets(v, t) for v, t in zip(edge, scalar)))))
            require(not sum(O) and O[a] == obs[a] and O[c] == O[f] == 0)
            e = sum(Fraction(x, m) for x, m in zip(O, mod))
            rows, W, det, inv = systems[edge]
            Y = fractions_of_solution(inv, [mod[j] for j in rows],
                                      [obs[j]-O[j] for j in rows], det)
            right = Fraction(S, P) - s - u - w - e
            require(Y[0] == u and Y[3] == w and Y[6] == right % 1)
            if S == tests[-1]:
                require(right == Fraction(-1, mod[9]))
            outside += int(not 0 <= right < 1)
            Y[6] = right
            X = times(kernels[edge], Y)
            require(all(x.denominator == 1 and -H <= x <= p+H for x in X))
            X = list(map(int, X))
            require(sum(point(v, X[3*j:3*j+3], scalar[j])
                        for j, v in enumerate(edge)) == S)
            total += 1
    require(hit == set(lookup.values()) and outside)
    return total, outside


def ceil_root(n, h):
    low, high = 0, 1
    while high**h < n:
        high *= 2
    while high-low > 1:
        m = (low+high)//2
        if m**h < n:
            low = m
        else:
            high = m
    return high


def repairs():
    count_blocks = 0
    for h, P, mask in product(range(2, 7), range(1, 22), range(1, 32)):
        missing = [i for i in range(5) if mask & (1 << i)]
        k = len(missing)
        r = ceil_root(k*P, h)
        A = {r**i*d for i in range(h-1) for d in range(r)}
        for m in missing:
            A.update(range(m*P, (m+1)*P, r**(h-1)))
        require(len(A) <= h*r + k)
        sums = {0}
        for _ in range(h):
            sums = {x+y for x, y in product(A, sums) if x+y < 5*P}
        for m in missing:
            require(all(x in sums for x in range(m*P, (m+1)*P)))
            count_blocks += 1
    return count_blocks


def restricted_repairs():
    checks = clips = 0
    for h, N in product(range(2, 7), range(7, 76, 4)):
        for r in range(2, 12):
            D = r**(h-1)
            if D >= N:
                continue
            small = [[r**i*t for t in range(r)] for i in range(h-1)]
            for ell in range(h):
                digits = [[N-x if i < ell else x for x in row]
                          for i, row in enumerate(small)]
                C = sum((r-1)*r**i for i in range(ell))
                require(all(0 <= x <= N for row in digits for x in row))
                sums = set(map(sum, product(*digits)))
                require(sums == set(range(ell*N-C, ell*N-C+D)))
                for T in range(N+1):
                    y0 = D*((T+C)//D)
                    clips += int(y0 > N)
                    y = min(N, y0)
                    require(0 <= y <= N and ell*N+T-y in sums)
                    checks += 1
    require(clips > 0)
    return checks, clips


if __name__ == "__main__":
    print("three-stamp digit decodings by special count, signed swaps", check_digits())
    print("simultaneous difference inputs and images", simultaneous())
    print("exhaustive three-stamp targets", whole_block())
    print("three-bucket targets, boundary excursions", multi_bucket())
    print("repaired blocks over orders 2 to 6", repairs())
    print("restricted repairs, including clipped summands", restricted_repairs())
