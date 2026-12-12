"""Exact examples for the graph and lifting arguments. Python standard library only."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm, prod
from random import Random


def require(test):
    if not test:
        raise ArithmeticError("a finite check failed")


def slot_reuse():
    # Four disjoint edges. Two exact sums reuse both slots in a single bucket.
    p, g, margin = 79, 2, 26
    q = isqrt(p // g)
    mod = (p, p + 6, p + 12)
    P = prod(mod)
    edges = {(14, 0): (1, 13), (14, 1): (3, 11),
             (15, 0): (6, 9), (15, 1): (7, 8)}
    seen = set()
    both = set()
    inputs = list(product(range(margin, p - margin), range(q)))
    for (s, slot), (a, b) in edges.items():
        require(a + b == s)
        for (t, r), (u, z) in product(inputs, repeat=2):
            off = slot * q * q + q * z
            first = a * P + P // mod[0] * r + P // mod[1] * t - P // mod[2] * r
            second = b * P + P // mod[0] * off + P // mod[2] * (u - off)
            require((first // P, second // P) == (a, b))
            total = first + second
            require(total not in seen)
            seen.add(total)
            both.add(total // P - s)
            require(14 <= total // P < 19)
            x, y, w = [total * pow(P // m, -1, m) % m for m in mod]
            slot2, pair = divmod(x, q * q)
            z2, r2 = divmod(pair, q)
            s2 = (total * p - P * y) // (P * p)
            require(edges[s2, slot2] == (a, b))
            u2 = (w + x) % mod[2]
            require((y, r2, u2, z2) == (t, r, u, z))
    require(both == {0, 1} and len(seen) == len(edges) * len(inputs)**2)
    return len(seen)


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


def generic_lift():
    # The two ends of one edge are incident with two different other buckets.
    rng = Random(819840)
    marks = (1, 13, 3, 11, 6, 9, 7, 8, 4, 12)
    edges = ((0, 1), (2, 3), (4, 5), (6, 7), (0, 8), (1, 9))
    domain = [4, 14, 24]
    incident = [{} for _ in marks]
    lookup = {}
    for a, b in edges:
        s = marks[a] + marks[b]
        i = domain.index(s - (s - 4) % 5)
        slot = int((s, 0) in lookup)
        require(0 <= s - domain[i] < 4 and (s, slot) not in lookup)
        lookup[s, slot] = (a, b)
        for k, v in enumerate((a, b)):
            require(i not in incident[v])
            incident[v][i] = (k, slot)
    for a, b in edges:
        require(len(incident[a].keys() & incident[b].keys()) == 1)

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

    D = lcm(5040, *(row[2] for row in systems.values()))
    p = 10**8 * D + 1
    mod = [p + j * D for j in range(7)]
    P = prod(mod)
    require(all(gcd(m, n) == 1 for m, n in combinations(mod, 2)))
    q = isqrt(p // 2)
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
        y = [i+j for i, j in zip(times(mats[v], x), offsets(v, r))]
        require(sum(y) == x[0])
        z = sum(P // m * u for m, u in zip(mod, y))
        require(0 <= z < P and 2*abs(z*p - x[0]*P) < margin*P)
        return marks[v] * P + z

    def decode(total):
        i = domain.index(total // P - (total // P - 4) % 5)
        obs = [total * pow(P // m, -1, m) % m for m in mod]
        slot, rem = divmod(obs[2*i], q*q)
        z, r = divmod(rem, q)
        s = (total*p - P*obs[2*i+1]) // (P*p)
        a, b = lookup[s, slot]
        rows, _, _, inv = systems[a, b]
        y = [t - u - v for t, u, v in zip(obs, offsets(a, r), offsets(b, z))]
        # The input is interior. In the kernel basis its coordinates are in (0,1).
        # Lift each observed residue to a multiple of D. Then inv times
        # this representative is integral even for nonunit determinants.
        lift = [(y[j] % mod[j]) * (1 - mod[j]) for j in rows]
        require(all(v.denominator == 1 for v in times(inv, lift)))
        w = times(inv, [Fraction(v, mod[j]) for v, j in zip(lift, rows)])
        x = times(kernels[a, b], [v % 1 for v in w])
        return (a, b), x, r, z

    count = 0
    for a, b in edges:
        for k in range(48):
            x = [rng.randrange(margin, p-margin) for _ in range(6)]
            r, z = rng.randrange(q), rng.randrange(q)
            if k < 8:
                x[0] = margin if k & 1 else p-margin-1
                x[3] = margin if k & 2 else p-margin-1
                r, z = (0, q-1) if k & 4 else (q-1, 0)
            total = encode(a, x[:3], r) + encode(b, x[3:], z)
            require(decode(total) == ((a, b), x, r, z))
            count += 1
    return count


def difference_test():
    # Check the unit-dilation count for all nonzero shifts.
    count = 0
    for Q in range(3, 82):
        units = [u for u in range(Q) if gcd(u, Q) == 1]
        for d in range(1, Q):
            hits = [0] * Q
            for u in units:
                hits[d * pow(u, -1, Q) % Q] += 1
            require(max(hits) <= gcd(d, Q))
            count += 1
    return count


def coarse_test():
    # Three intervals, independent residues. Count representations before rounding.
    counts = 0
    for Q in range(3, 41):
        weights = [1, 3, 2]
        w = [0] * 5
        for i, j in product(range(3), repeat=2):
            w[i+j] += weights[i]*weights[j]
        actual = [0]*(6*Q)
        for i, j in product(range(3*Q), repeat=2):
            actual[i+j] += weights[i//Q]*weights[j//Q]
        for s, v in enumerate(actual):
            k, r = divmod(s, Q)
            low = w[k] if k < len(w) else 0
            high = w[k-1] if k else 0
            require(v == (r+1)*low + (Q-1-r)*high <= Q*max(w))
            counts += 1
    return counts


if __name__ == "__main__":
    print("integer edge sums, complete single bucket", slot_reuse())
    print("exact multi-bucket decodings", generic_lift())
    print("unit dilation bounds", difference_test())
    print("coarse convolution counts", coarse_test())
