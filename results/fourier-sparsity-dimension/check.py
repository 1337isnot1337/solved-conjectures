"""Finite checks for the Fourier dimension proof. Standard Python, no network.

The integer and rational checks test identities in the argument. Numerical checks
use natural logs and test conditional information identities. The asymptotic
bounds and the assertion for all Boolean functions require the written proof.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, fsum, log
from random import Random


def check_powers():
    r = F(1, 4000)
    half = F(1, 2)
    light = half - 24*r
    generators = half + 29*r
    assert generators == F("0.50725") and light == F("0.494")
    assert F("0.06") - 7*F("0.008") == F("0.004")
    assert generators - F("0.008") + half + r == F("0.9995")
    assert 3*generators + 6*F("0.06") < 2
    assert (1 - F(1, 1000))**2 / 30 > 2*F(1, 1000)
    for j in (2, 8):
        p = -half - j*r
        assert 1 + (2*j+1)*r + 2*p == r
        assert p + half + r == -(j-1)*r
    assert 1 - 7*r + 1 + 6*r == 2 - r
    assert 1 + 5*r - light == generators
    q = F("0.495")
    assert light - q == -4*r
    assert q + half + r == 1 - 19*r < 1 - 17*r
    assert 1 - (half + r) == half - r


def sign(x):
    return (x > 0) - (x < 0)


def matching_terms(w):
    a, b, c, d, e, f = w
    return a*f, b*e, c*d


def check_trace():
    for weights in product(range(-2, 3), repeat=6):
        h = sum(matching_terms(weights))
        b = matching_terms(list(map(sign, weights)))
        p = sum(x*x for x in b)
        u = sum(x*y for x, y in combinations(b, 2))
        assert p + 3*u <= 12*int(h != 0)
    rng = Random(1635)
    for n in range(4, 15):
        for _ in range(12):
            B = [[0]*n for _ in range(n)]
            for i, j in combinations(range(n), 2):
                B[i][j] = B[j][i] = rng.choice((-1, 0, 1))
            deg = [sum(x*x for x in row) for row in B]
            tr = sum(sum(x*y for x, y in zip(a, b))**2 for a in B for b in B)
            p = u = 0
            for four in combinations(range(n), 4):
                b = matching_terms([B[i][j] for i, j in combinations(four, 2)])
                u += sum(x*y for x, y in combinations(b, 2))
                p += sum(x*x for x in b)
            assert tr == 8*u + 2*sum(x*x for x in deg) - sum(deg)
            assert p == comb(sum(deg)//2, 2) - sum(comb(x, 2) for x in deg)


def walsh(values):
    a = list(values)
    step = 1
    while step < len(a):
        for lo in range(0, len(a), 2*step):
            for i in range(lo, lo + step):
                j = i + step
                a[i], a[j] = a[i] + a[j], a[i] - a[j]
        step *= 2
    return a


def xor_sum(xs):
    ans = 0
    for x in xs:
        ans ^= x
    return ans


def check_support(S):
    differences = Counter(a ^ b for a, b in combinations(S, 2))
    assert all(k >= 2 for k in differences.values())
    for a in S:
        others = [x for x in S if x != a]
        edges = [(x, y) for x, y in combinations(others, 2) if a ^ x ^ y in S]
        assert len(edges) == sum(differences[a ^ b] - 1 for b in others)
        degree = Counter(i for e in edges for i in e)
        assert all(degree[x] == 2*differences[a ^ x] - 2 for x in others)
    # For all cuts into cosets of a line count exactly the identifications.
    for d, k in differences.items():
        assert k == len(S) - len({min(a, a ^ d) for a in S})


def all_signs():
    count = 0
    distinct = 0
    for n in range(1, 5):
        size = 1 << n
        supports = set()
        for rest in product((-1, 1), repeat=size-1):
            f = (1,) + rest
            a = walsh(f)
            # Entries away from zero in the convolution, with exact signs.
            assert walsh([x*x for x in walsh(a)]) == [size**3] + [0]*(size-1)
            supports.add(tuple(i for i, x in enumerate(a) if x))
            count += 1
        for S in supports:
            check_support(S)
        distinct += len(supports)
    return count, distinct


def check_quotients():
    rng = Random(7639907851)
    counts = Counter()
    for _ in range(100):
        H = rng.sample(range(1, 1 << rng.randrange(7, 14)), rng.randrange(6, 14))
        D = {0}
        steps = []
        while True:
            projection = {min(h ^ d for d in D): h for h in H}
            L = sorted(set(projection) - {0})
            # Toy threshold of two disjoint representations, no asymptotics.
            reps = defaultdict(list)
            found = None
            for length in range(1, 8):
                for A in combinations(L, length):
                    b = xor_sum(A)
                    if b == 0:
                        continue
                    B = next((B for B in reps[b] if set(B).isdisjoint(A)), None)
                    if B is not None:
                        found = b, A, B
                        break
                    reps[b].append(A)
                if found:
                    break
            if not found:
                break
            b, A, B = found
            steps.append([[projection[x] for x in C] for C in (A, B)])
            assert b not in D
            D |= {x ^ b for x in D}
        # Either witness at each step spans the final quotient kernel jointly.
        for choices in product(*steps):
            span = {0}
            for A in choices:
                span |= {x ^ xor_sum(A) for x in span}
            assert span == D
        counts["steps"] += len(steps)
        circuits = []
        sums = Counter()
        for length in range(9):
            for A in combinations(L, length):
                b = xor_sum(A)
                if length <= 4:
                    sums[b] += 1
                if length and not b and not any(C.issubset(A) for C in circuits):
                    circuits.append(set(A))
        for A in combinations(L, 4):
            if not any(len(C.intersection(A)) >= 2 for C in circuits):
                assert xor_sum(A) and sums[xor_sum(A)] == 1
                counts["unique"] += 1
    assert min(counts["steps"], counts["unique"]) > 0
    return counts


def tv(p, q):
    return sum(abs(p.get(x, 0) - q.get(x, 0)) for x in p.keys() | q.keys()) / 2


def entropy(p):
    return -fsum(float(x)*log(x) for x in p.values() if x)


def check_lists():
    tested = 0
    for size in range(2, 6):
        # The hidden position is not part of the observed list.
        for q in range(2, 5):
            base = F(1, size**q)
            for weights in (range(1, size+1), [0]*(size-1) + [1], [3, 1] + [0]*(size-2)):
                Q = [F(x, sum(weights)) for x in weights]
                law = Counter()
                for i, y, rest in product(range(q), range(size), product(range(size), repeat=q-1)):
                    law[rest[:i]+(y,)+rest[i:]] += Q[y] / (q*size**(q-1))
                assert sum(law.values()) == 1
                for w in product(range(size), repeat=q):
                    assert law[w] / base == sum(size*Q[y] for y in w) / q
                kl = -entropy(law) - log(base)
                assert kl <= fsum(p*log(1+size*p/q) for p in Q) + 1e-12
                tested += 1
    return tested


def check_walk():
    # A connected irregular multigraph on a binary plane. Both orientations of
    # the adjacency are included. Parallel edges use different label orders.
    G = range(4)
    graph = defaultdict(list)
    for i, (u, v) in enumerate([(0, 1), (1, 2), (0, 2), (2, 0), (0, 3), (2, 3)]):
        x, y = sorted(set(G) - {u, v})
        if i % 2:
            x, y = y, x
        graph[u].append((v, x, y))
        graph[v].append((u, x, y))
    vol = sum(map(len, graph.values()))

    def outcomes(x, y):
        for filler in G:
            yield (x, filler), (y, filler)
            yield (filler, x), (filler, y)

    # Enumerate a stationary walk of two steps, with a shared filler on the
    # two sides of each step. All probabilities are rational.
    law = Counter()
    for a in G:
        for b, x, y in graph[a]:
            for d, z, w in graph[b]:
                p = F(1, vol*len(graph[b]) * 8**2)
                for first, obs1 in outcomes(x, y):
                    for second, obs2 in outcomes(z, w):
                        assert a ^ xor_sum(first+second) == d ^ xor_sum(obs1+obs2)
                        law[a, b, y, obs1, obs2, d, first, second] += p
    assert sum(law.values()) == 1

    def marginal(*idx):
        out = Counter()
        for row, p in law.items():
            out[tuple(row[i] for i in idx)] += p
        return out

    assert marginal(0, 3, 1) == marginal(1, 4, 5)

    def info(i, j, given=()):
        def h(indices):
            return entropy(marginal(*indices))
        return h(i+given) + h(j+given) - h(i+j+given) - h(given)

    future = (4, 5)
    old = info((1,), future)
    new = info((0,), (3,)+future)
    drop = info((1,), future, (0,))
    extra = info((0,), (3,), future)
    assert abs(old-new-drop+extra) < 1e-11
    assert info((2,), future, (0,)) <= drop + 1e-11
    assert extra <= info((0,)+future, (3,)) + 1e-11

    def conditioned(columns):
        rows = defaultdict(Counter)
        pi = marginal(0)
        for (a, *w), p in marginal(0, *columns).items():
            rows[a][tuple(w)] += p/pi[a,]
        return rows

    rows = conditioned(future)
    same_start = 0
    for a in G:
        neighbours = graph[a]
        coeff = F(1, len(neighbours)*vol)
        for b, *_ in neighbours:
            for d, *_ in neighbours:
                same_start += coeff * tv(rows[b], rows[d])
    assert float(same_start)**2 <= 2*drop + 1e-11
    return sum(64*len(graph[b]) for a in G for b, _, _ in graph[a])


def check_entropy_span():
    # Bound entropy from the rank of shifts with small total variation.
    total = 0
    for weights in product(range(3), repeat=8):
        if not any(weights):
            continue
        law = {i: F(w, sum(weights)) for i, w in enumerate(weights)}
        basis_span = {0}
        for d in range(1, 8):
            if 2*tv(law, {x ^ d: p for x, p in law.items()}) <= 1 and d not in basis_span:
                basis_span |= {x ^ d for x in basis_span}
        assert log(len(basis_span)) <= 2*entropy(law) + 1e-12
        total += 1
    return total


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions to run these checks.")
    check_powers()
    check_trace()
    print("Exponent inequalities, 15,625 weighted quadruples and 132 sign matrices passed.")
    count, distinct = all_signs()
    print(f"{count:,} signs up to global sign on 1 to 4 bits, {distinct:,} distinct supports.")
    counts = check_quotients()
    print(f"100 generator sets, {counts['steps']} contractions, {counts['unique']:,} unique sums.")
    print(f"{check_lists()} list laws, {check_walk():,} walk outcomes, "
          f"{check_entropy_span():,} measures on three bits passed.")
