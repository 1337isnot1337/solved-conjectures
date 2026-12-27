#!/usr/bin/env python3
"""Exact checks for PROOF.md (distinct-size hierarchically closed families).

1. Builds towers for small (t, R) and checks (T1)-(T3) on every point.
2. Builds complete set families from them (two blocks each) and checks every
   pair and every triple of sets, and random 4-, 5- and 6-tuples, with exact
   integer arithmetic. The sizes are checked to be pairwise distinct.
3. Checks the petal axioms, Lemma 2, Lemma 3 and Lemma 4 on those families.
4. Checks the numerical inequalities of Sections 5 and 6 with exact integers
   for 2 <= t <= 9 and the value of R used in the proof.

This is a check of finite cases. It does not replace the written proof.
"""
import itertools, math, random, sys
from fractions import Fraction as Fr
from collections import defaultdict


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


def tower(t, R):
    """Points are tuples (node index at level 1, ..., node index at level k)."""
    X = [(i,) for i in range(R)]
    zeta, L, G = R, 1, [None, None]          # G[k] for k >= 2
    for k in range(1, t):
        z, Q = zeta, next_prime(k * zeta)
        new = []
        for u in range(z):
            for v in range(Q):
                copy = u * Q + v
                for x in X:
                    # slope of (level j, part i) is j*z+i, distinct mod Q
                    path = tuple(i * Q + (v - (j * z + i) * u) % Q
                                 for j, i in enumerate(x))
                    new.append(path + (copy,))
        X = new
        G.append(L)
        L, zeta = L * z, z * Q
    return X, zeta, L, G


def check_tower(X, t, H, L, G):
    assert len(X) == H * L
    for k in range(t):
        c = defaultdict(int)
        for x in X:
            c[x[k]] += 1
        assert len(c) == H and set(c.values()) == {L}
    for j in range(t):
        for k in range(j + 1, t):
            c, fut = defaultdict(int), {}
            for x in X:
                key = (x[j], x[k])
                c[key] += 1
                assert fut.setdefault(key, x[k:]) == x[k:]
            assert set(c.values()) == {G[k + 1]}


def offsets(t, H, G, lam):
    D, Del = [None, 0], [None, None]
    for k in range(2, t + 1):
        sig = sum((i - 1) * (G[k] // G[i]) * Del[i] for i in range(2, k))
        D.append(D[k - 1] + t * H + lam * G[k] + sig)
        Del.append(D[k] + t * H - lam * G[k])
    return D, Del


def block(X, t, H, L, G, lam, B):
    """Return s(v) and the units as (path, multiplicity)."""
    D, Del = offsets(t, H, G, lam)
    s = {(k, i): B + D[k] + t * i + (k % t) for k in range(1, t + 1) for i in range(H)}
    fut = {}
    for x in X:
        nodes = tuple((k + 1, x[k]) for k in range(t))
        for j in range(t):
            for k in range(j + 1, t):
                fut[(nodes[j], nodes[k])] = (nodes[j],) + nodes[k:]
    filled = defaultdict(int)
    units = [(tuple((k + 1, x[k]) for k in range(t)), lam) for x in X]
    for e in sorted(fut, key=lambda e: e[1][0]):
        p, q = e
        d = s[q] - s[p] - lam * G[q[0]] - filled[e]
        assert 0 <= d <= Del[q[0]]
        if d:
            units.append((fut[e], d))
            for a, b in itertools.combinations(fut[e], 2):
                filled[(a, b)] += d
    return s, units


def family(t, R, alpha, beta, lams):
    """Petals as bitsets over atoms (one atom per unit class), with exact weights."""
    X, H, L, G = tower(t, R)
    check_tower(X, t, H, L, G)
    sizes, petals, weights, B = [], [], [], 0
    for lam in lams:
        s, units = block(X, t, H, L, G, lam, 0)
        load = defaultdict(int)
        for path, w in units:
            for v in path:
                load[v] += w
        need = max(math.ceil(Fr(alpha * load[v], beta - alpha) - s[v]) for v in s)
        step = t * H
        B = max(B + step, step * math.ceil(Fr(max(need, 0), step)))
        P = defaultdict(int)
        for path, w in units:
            for v in path:
                P[v] |= 1 << len(weights)
            weights.append(alpha * w)
        for v in s:
            sv = s[v] + B
            priv = (beta - alpha) * sv - alpha * load[v]
            assert priv >= 0
            P[v] |= 1 << len(weights)
            weights.append(priv)
            sizes.append(sv); petals.append(P[v])
    order = sorted(range(len(sizes)), key=lambda i: sizes[i])
    n = sum(weights) + alpha * max(sizes)
    return n, [sizes[i] for i in order], [petals[i] for i in order], weights


def weigh(I, weights):
    total = 0
    while I:
        b = I & -I
        total += weights[b.bit_length() - 1]
        I ^= b
    return total


def expand(s, P, weights, alpha, n):
    """The actual subsets of [n] as integers with n bits."""
    start, pos = [], 0
    for w in weights:
        start.append(pos); pos += w
    sets = []
    for sv, I in zip(s, P):
        A = ((1 << (alpha * sv)) - 1) << pos
        while I:
            b = I & -I
            k = b.bit_length() - 1
            A |= ((1 << weights[k]) - 1) << start[k]
            I ^= b
        assert A >> n == 0
        sets.append(A)
    return sets


def check_family(n, s, P, weights, alpha, beta, rng):
    m = len(P)
    assert len(set(s)) == m
    for i in range(m):
        assert alpha * s[i] + weigh(P[i], weights) == beta * s[i]
    kinds, trip = [0, 0], 0
    for i in range(m):
        Pi = P[i]
        for j in range(i + 1, m):
            I = Pi & P[j]
            trip += m - j - 1
            if not I:
                kinds[0] += 1          # size alpha*s[i]; so are all further intersections
                continue
            kinds[1] += 1
            assert weigh(I, weights) == alpha * (s[j] - s[i])
            for k in range(j + 1, m):  # any further petal keeps all of I or none of it
                J = I & P[k]
                assert J == 0 or J == I
    # the same family as explicit subsets of [n]
    sets = expand(s, P, weights, alpha, n)
    for i in range(m):
        assert sets[i].bit_count() == beta * s[i]
    for r in (2, 3, 4, 5, 6):
        for _ in range(1500):
            idx = rng.sample(range(m), r)
            I = sets[idx[0]]
            for i in idx[1:]:
                I &= sets[i]
            assert I.bit_count() in {alpha * s[i] for i in idx}
    return kinds, trip


def check_upper_lemmas(s, P, weights, alpha):
    """Petal axioms and Lemmas 2-4, with sizes a_i = beta s_i and theta = alpha/beta."""
    m = len(P)
    R, W = {}, {}
    for i in range(m):
        for j in range(i + 1, m):
            I = P[i] & P[j]
            if I:
                R[i, j], W[i, j] = I, alpha * (s[j] - s[i])
    psi = lambda z: 2 * math.log(1 + math.log2(z)) / math.log(10 / 9)
    chains = 0
    for p in range(m):
        ups = [v for v in range(p + 1, m) if (p, v) in R]
        for v in ups:
            I = R[p, v]
            rem, nxt, depth = I, [], 0
            for u in ups:
                if u > v:
                    break
                J = R[p, u] & I
                if J:
                    assert J == R[p, u]
                    depth += W[p, u]
                    w = weigh(J & rem, weights)
                    rem &= ~J
                    if w:
                        nxt.append((s[u] - s[p], w))
            assert rem == 0
            f, tot = s[v] - s[p], W[p, v]
            assert sum(w for _, w in nxt) == tot
            assert depth <= sum(w * (1 + psi(f / e)) for e, w in nxt) + 1e-6
            acc = 0
            for e, w in sorted(nxt):
                acc += w
                if 2 * acc >= tot:
                    M = e
                    break
            for r in ups:
                if r > v and I & P[r]:
                    assert I & P[r] == I
                    g = s[r] - s[p]
                    assert g >= 2 * f and 12 * M * g >= f * f
                    chains += 1
    return len(R), chains


def check_numbers(t):
    R = 3 * t * math.factorial(t + 1)
    zeta, L, G = R, 1, [None, None]
    for k in range(1, t):
        G.append(L)
        # any prime Q in [k zeta, 2 k zeta]; the largest admissible value is used
        # as an upper bound and the smallest as a lower bound
        L, zeta = L * zeta, 2 * k * zeta * zeta
    H = zeta
    assert L <= H and (2 * t * H).bit_length() <= 2 ** (t - 1) * ((2 * t * R).bit_length()) + 1
    lam = 2 * R * t * H
    D, Del = offsets(t, H, G, lam)
    for k in range(2, t + 1):
        assert Del[k] * R <= 3 * math.factorial(k) * lam * G[k]
        assert D[k] <= 2 * lam * G[k]
    load = sum((k - 1) * (L // G[k]) * Del[k] for k in range(2, t + 1))
    assert load * t <= lam * L
    return R, H.bit_length()


CASES = [(2, 5, 1, 2, (2, 4)), (3, 2, 1, 2, (3, 6)), (3, 2, 2, 3, (3, 3)),
         (3, 2, 2, 5, (6, 30)), (3, 3, 1, 3, (60,))]


def run_case(i):
    rng = random.Random(3270 + i)
    t, R, a, b, lams = CASES[i]
    n, s, P, weights = family(t, R, a, b, lams)
    kinds, trip = check_family(n, s, P, weights, a, b, rng)
    links, chains = check_upper_lemmas(s, P, weights, a)
    print(f"t={t} R={R} theta={a}/{b} multipliers={lams}: {len(P)} sets on {n} points, "
          f"pairs small/large {kinds[0]}/{kinds[1]}, {trip} triples, "
          f"{links} meeting petal pairs, {chains} chains", flush=True)


def run_tower():
    X, H, L, G = tower(4, 2)
    check_tower(X, 4, H, L, G)
    print(f"tower t=4 R=2: H={H} L={L} G={G[2:]} |X|={len(X)}: (T1)-(T3) verified", flush=True)


def run_numbers():
    for t in range(2, 10):
        R, bits = check_numbers(t)
        print(f"numerical bounds t={t}: R={R}, H has at most {bits} bits: verified", flush=True)


if __name__ == "__main__":
    parts = sys.argv[1:] or [str(i) for i in range(len(CASES))] + ["tower", "numbers"]
    for part in parts:
        {"tower": run_tower, "numbers": run_numbers}.get(part, lambda: run_case(int(part)))()
    print("PASSED:", " ".join(parts))
