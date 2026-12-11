"""Exact finite checks for the logarithmic representation problem.

Run with Python 3.12 or later. No randomness or external libraries. Checks
of identities at small parameters cannot certify an asymptotic theorem.
The orbit decoder and bin test adapt the two-sided stability verifier at
research commit b761a7693667046d20cca164b7c4ae3227a3a133.
"""

from collections import Counter, defaultdict
from itertools import product
from math import isqrt


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def norm_colors():
    """Odd blocks 1,3 over F_5, with all centers and directions."""
    p = 5
    check(all((x**3 + x + 1) % p for x in range(p)), "irreducible cubic")
    # Matrix of multiplication by a+bX+cX^2 modulo X^3+X+1.
    def norm(a, b, c):
        u, v, w = (a, b, c), (-c, a-c, b), (-b, -b-c, a-c)
        return sum(u[i] * (v[(i+1)%3]*w[(i+2)%3] - v[(i+2)%3]*w[(i+1)%3])
                   for i in range(3)) % p

    vectors = list(product(range(p), repeat=4))
    color = {}
    for t, a, b, c in vectors:
        n = norm(a, b, c)
        check((n == 0) == (a == b == c == 0), ("norm", a, b, c))
        color[t, a, b, c] = (t + n) % p
    zeros = 0
    for v in vectors:
        for w in vectors:
            def endpoint(z):
                return color[tuple((a+z*b) % p for a, b in zip(v, w))]
            if endpoint(1) == endpoint(-1) and endpoint(2) == endpoint(-2):
                check(not any(w), ("color collision", v, w))
                zeros += 1
    check(zeros == len(vectors), "zero directions")
    return len(vectors)**2


def lift_pairs():
    """Test nonrational radii in the order Z[sqrt(2)] at a split prime."""
    p = 577
    root = next(x for x in range(p) if (x*x-2) % p == 0)
    reps = {}
    for a, b in product(range(-32, 33), repeat=2):
        t = (a + root*b) % p
        reps[t] = min(reps.get(t, (10**6,)), (a*a+b*b, a, b))
    check(len(reps) == p and max(x[0] for x in reps.values()) < 32*32,
          "search radius contains global minimizers")
    half = pow(2, -1, p)
    close = {}
    for x, y in product(range(p), repeat=2):
        _, a, b = reps[x]
        _, c, d = reps[y]
        if (a-c) % 2 or (b-d) % 2:
            continue
        center = (x+y)*half % p
        check(reps[center][1:] == ((a+c)//2, (b+d)//2),
              ("integral midpoint", x, y))
        if x != y and max(abs(a-c), abs(b-d)) <= 5:
            close[center, (x-y)*half % p] = (a-c, b-d)
    matches = 0
    for (center, h), (a, b) in close.items():
        v = close.get((center, root*h % p))
        if v is not None:
            check(v == (2*b, a), ("algebraic lift", center, h))
            matches += 1
    check(matches > p, "nontrivial pairs required")
    return matches


def prescribed_signs():
    """Realize every sign pattern on 13,14,15 via the primes 13,7,5."""
    # Unused factors 2 and 3 contribute +1. Pick a residue class for p,
    # then find an actual prime in that class by bounded trial division.
    cases = 0
    for targets in product((-1, 1), repeat=3):
        a, modulus = 1, 24
        for sign, q in zip(targets, (13, 7, 5)):
            r = next(x for x in range(1, q)
                     if pow(x, (q-1)//2, q) == sign % q)
            a += modulus * ((r-a)*pow(modulus, -1, q) % q)
            modulus *= q
        p = next(x for x in range(a, a+100*modulus, modulus)
                 if x > 30 and all(x % v for v in range(2, isqrt(x)+1)))
        for u, target in zip((13, 14, 15), targets):
            check(pow(u, (p-1)//2, p) == target % p, ("signs", p, u))
            cases += 1
    return cases



def two_planes():
    """All targets for two periods and one off-diagonal matrix change."""
    p, s, t = 13, 3, 5
    residues = range(p)
    chi = [pow(x, (p-1)//2, p) for x in residues]
    chi = [x if x < p-1 else -1 for x in chi]
    inv = [0] + [pow(i, -1, p) for i in range(1, p)]
    denoms = set()
    cells = 0
    for i in range(s*t):
        k = s*t-1-i
        u, v, U, V = 1+i % s, 1+k % s, 2+i % t, 2+k % t
        denoms.add((u, U))
        # Horizontal pair x,a. The first matrix row changes 3 -> 7.
        def mapped(x, a, r, q, coeff):
            return ((x*x*inv[r]+coeff*a) % p, (a*a*inv[q]+4*x) % p)

        direct = Counter()
        for x, a, y, b in product(residues, repeat=4):
            h, j = mapped(x, a, u, U, 3)
            H, J = mapped(y, b, v, V, 7)
            direct[(x+y) % p, (a+b) % p, (h+H) % p, (j+J) % p] += 1
        # Construct the slow-coordinate list from the common target only.
        lists = defaultdict(list)
        for a, b in product(residues, repeat=2):
            A = (a+b) % p
            B = (a*a*inv[U]+b*b*inv[V]) % p
            lists[A, B].append(b)
            z = a*inv[U] % p
            check(((z*(U+V)-A)**2*U-V*((U+V)*B-A*A)) % p == 0,
                  "normalized symmetric radii")
        for X, A, Y, B in product(residues, repeat=4):
            pred = 0
            for b in lists[A, (B-4*X) % p]:
                rhs = Y - 3*A - 4*b
                pred += 1 + chi[u*v % p] * chi[((u+v)*rhs-X*X) % p]
            check(direct[X, A, Y, B] == pred <= 4, ("two planes", i, X, A, Y, B))
            cells += 1
    check(len(denoms) == s*t, "period independence")
    return cells


def cyclic():
    """Verify the good middle-digit rule against the exact integer sums."""
    p, m = 13, 3
    M = m*m
    plane = [(a, a*a*pow(i, -1, p) % p) for a in range(1, p) for i in range(1, 4)]
    counts = Counter(((x+u) % p, (y+v) % p)
                     for (x, y), (u, v) in product(plane, repeat=2))
    base = [(x + p*a + p*M*((y+(a//m)**2) % p), a)
            for (x, y), a in product(plane, range(M))]
    check(len(base) == len({v for v, _ in base}), "cyclic set size")
    mod = p*p*M
    sums = Counter(((x+y) % mod, a) for (x, a), (y, _) in product(base, repeat=2))
    tested = 0
    for n in range(mod):
        x, b, y = n % p, n // p % M, n // (p*M)
        bad = zero = 0
        for a in range(M):
            other = (b-a) % M
            if other % m == 0:
                bad += 1
                continue
            t = (y-(a//m)**2-(other//m)**2-(a+other)//M) % p
            zero += (x, t) == (0, 0)
            check(sums[n, a] == counts[x, t], ("middle digits", n, a))
            tested += 1
        check(bad == m and zero <= 4*m, ("omissions", n))
    return tested


def zero_diagonal():
    """The rank loss when the diagonal entry of each row is removed."""
    p, a = 3, 4
    vectors = list(product(range(p), repeat=a))
    pairs = 0
    def independent(x, y, deleted):
        rows = [(b, c) for i, (b, c) in enumerate(zip(x, y)) if i != deleted]
        return any((b*f-c*e) % p for (b, c), (e, f) in product(rows, repeat=2))
    for x, y in product(vectors, repeat=2):
        if independent(x, y, None):
            losses = sum(not independent(x, y, i) for i in range(a))
            check(losses <= 2, ("rank losses", x, y))
            pairs += 1
    check(pairs == (p**a-1)*(p**a-p), "independent tuple count")
    return pairs


def transfer(L, ell, P):
    """Try every pair of common residues and every extra digit pair."""
    U = L // ell
    inv = pow(U, -1, P)
    C = [inv * (l // ell) % P for l in range(L)]
    seen = set()
    for a, b in product(range(L), repeat=2):
        e, target = divmod(a + b, L)
        f = (a % ell + b % ell) // ell
        seen.add((e, f))
        check((C[a] + C[b] - inv * (target // ell + e * U - f)) % P == 0,
              ("carry", a, b, ell))
        for extra in range(P):
            # Direct construction from uncorrected indices.
            h_a = (7*a + 3*b + extra) % (4 * P)
            h_b = (a + 2*b + 3*extra) % 5
            first = a + L * h_a
            second = b + L * (extra + P * h_b)
            n = first + second
            z = (second // ell) % P
            w_a, w_b = first // L + C[a], second // (L*P)
            u = inv * z % P
            check((u - C[b]) % P == extra, ("lift", a, b, extra))
            if P == 2:
                check(z == (second % (2*ell)) // ell, "new row bit")
                check(first // L + 2*w_b == n // L - e - (z-C[b]) % 2,
                      ("row doubling", a, b, extra))
                continue
            # Model a list starting at another representative, with exact
            # ordinary difference known. Compare using integer arithmetic.
            precision = 7
            c0 = C[(3*a+5*b) % L]
            approximation = ((precision*c0 // P) * P
                             + precision*(C[b]-c0))
            check(0 <= precision*C[b]-approximation < P, "threshold")
            branch = u < C[b]
            if abs(precision*u - approximation) > P:
                check(branch == (precision*u < approximation), "branch")
            rhs = n // L - e + C[a] + C[b] - u - P*branch
            check(w_a + P * w_b == rhs, ("transfer", a, b, extra))
            check(abs(rhs - (n // L - e)) <= P, ("range", a, b, extra))
            # Recover all possible extra pairs from the smaller vertex alone.
            choices = {(U * (n // L - w_a) + target // ell - guess) % P
                       for guess in range(1 + (ell > 1))}
            check(z in choices and len(choices) <= 2, ("neighbors", a, b, z))
    check(len(seen) == 2 * (1 + (ell > 1)), ("missing carries", seen))
    return L*L*P


def bins():
    tests = 0
    for p in (3, 5, 7, 11, 17, 43):
        carries = {}
        for x, y, incoming in product(range(p), range(p), range(2)):
            outgoing, digit = divmod(x + y + incoming, p)
            key = (3*x // p, 3*y // p, incoming, digit)
            check(carries.setdefault(key, outgoing) == outgoing, ("bins", key))
            tests += 1
    return tests


def reduce_differences(diffs, modulus, first):
    """Decode differences of ordinary representatives using one sorted cut."""
    offsets = [v % modulus for v in diffs]
    # The encoder retains only the number of offsets crossing the boundary.
    count = sum(a >= modulus - first % modulus for a in offsets)
    cut = sorted(offsets)[len(offsets)-count] if count else modulus
    return [a - modulus * (a >= cut) for a in offsets]


def reconstruct(residues, physical, v1, v2):
    """Reconstruct all right-side corrections in one equal-modulus orbit."""
    R, p, aux = 8, 7, 9
    ell, U = p*p, R*aux
    L, P = ell * U, p*p
    inv = pow(U, -1, P)
    target = sum(residues[0]) % L
    nrows = len(residues)
    v = min(v1, v2)
    diffs, small, remainders, wrap = [], [], [], []
    initial = []
    for side in range(2):
        # Physical digit differences and rows determine the CRT difference.
        x0 = residues[0][side]
        i0, a0, b0 = physical[0][side]
        delta = []
        for row in physical:
            i, a, b = row[side]
            raw = a - a0 + p * (b - b0)
            raw += ell * (((i - i0 - raw) * pow(ell, -1, R)) % R)
            raw += R*ell * ((-raw * pow(R*ell, -1, aux)) % aux)
            delta.append(raw)
        dx = reduce_differences(delta, L, x0)
        check(dx == [xs[side] - x0 for xs in residues], "CRT differences")
        wrap.append(dx)
        dr = reduce_differences(dx, ell, x0)
        remainders.append(dr)
        dq = [(a - b) // ell for a, b in zip(dx, dr)]
        c0 = inv * (x0 // ell) % P
        initial.append(c0)
        dc = reduce_differences([inv * q for q in dq], P, c0)
        diffs.append(dc)
        small.append(reduce_differences(dc, 2**v, c0))

    e0 = sum(residues[0]) // L
    f0 = sum(x % ell for x in residues[0]) // ell
    # The carry congruence leaves just one ordinary lift bit.
    base = inv * (target // ell + e0 * U - f0) % P
    base += P * (sum(initial) >= P)
    low_sum = base % (2**v)
    low_sum += 2**v * (sum(c % (2**v) for c in initial) >= 2**v)
    high_side = int(v2 > v1)
    width = 2**abs(v1-v2)
    high = (initial[high_side] // (2**v)) % width
    answer = []
    for r in range(nrows):
        e = e0 + (wrap[0][r] + wrap[1][r]) // L
        f = f0 + (remainders[0][r] + remainders[1][r]) // ell
        csum = base + diffs[0][r] + diffs[1][r]
        check((csum - inv*(target // ell + e*U - f)) % P == 0, "orbit carry")
        added = (diffs[high_side][r] - small[high_side][r]) // (2**v)
        answer.append(low_sum + small[0][r] + small[1][r]
                      + 2**v * ((high + added) % width) - e)
    return answer


def orbit_test():
    """Match a direct residue-pair histogram to decoded orbit lists."""
    R, p, aux, s = 8, 7, 9, 3
    W, L = R*p*p, R*p*p*aux
    E = (0, 1, 2, 3, 6)

    def add_row(i, x, e, side):
        u = 1 + i % s
        y = x*x*pow(u, -1, p) % p
        h = (x + i * 3) % p
        v = (y + i * 5) % p
        l = h + p*v
        l += p*p * ((i - l) * pow(p*p, -1, R) % R)
        # A single plane leaves the empty auxiliary point after truncation.
        l += W * ((e + 3*side - l) * pow(W, -1, aux) % aux)
        color = x*pow(u, -1, p) % p % 3
        return l, (i, color, 3*h // p, 3*v // p), (i, h, v)

    def direct_side(side):
        for l in range(L):
            i = l % R
            h, v = l % p, (l // p) % p
            x, y = (h - i*3) % p, (v - i*5) % p
            u = 1 + i % s
            if (u*y-x*x) % p == 0 and (l-3*side) % aux in E:
                color = next(c for c in range(p) if (u*c-x) % p == 0) % 3
                yield l, (i, color, 3*h // p, 3*v // p)

    cutoffs = ((0, 0), (6, 6), (3, 1), (0, 2), (5, 6), (5, 4), (2, 2))
    expected = Counter()
    for (a, ka), (b, kb) in product(direct_side(0), direct_side(1)):
        e, target = divmod(a+b, L)
        v1, v2 = cutoffs[target % len(cutoffs)]
        ca, cb = (pow(R*aux, -1, p*p) * (u // (p*p)) % (p*p) for u in (a, b))
        shift = ca % (2**v1) + cb % (2**v2) - e
        expected[target, ka, kb, shift] += 1

    # To test all rows, retain even collisions of the toy color.
    groups = defaultdict(list)
    for i, k in product(range(R), repeat=2):
        groups[i+k, i % s].append((i, k))
    masks = [[[add_row(i, x, e, side) for i in range(R)]
              for x, e in product(range(p), E)] for side in (0, 1)]
    mult = largest = 0
    for left, right in product(*masks):
        for rows in groups.values():
            pieces = defaultdict(list)
            for i, k in rows:
                a, ka, pa = left[i]
                b, kb, pb = right[k]
                pieces[(a+b) % L].append(((a, b), (pa, pb), (ka, kb)))
            for target, values in pieces.items():
                cutoff = cutoffs[target % len(cutoffs)]
                residues, physical, keys = zip(*values)
                if len(values) > 1:
                    mult += 1
                    largest = max(largest, len(values))
                shifts = reconstruct(residues, physical, *cutoff)
                for (ka, kb), shift in zip(keys, shifts, strict=True):
                    edge = target, ka, kb, shift
                    check(0 < expected[edge] <= 2 * len(E), ("weight", edge))
                    expected[edge] -= 1
    check(not any(expected.values()), "incomplete orbit list")
    check(mult > 0 and largest >= 2, "no nontrivial orbit")
    return R*R * len(masks[0])*len(masks[1]), len(expected), mult, largest


if __name__ == "__main__":
    print("Norm centers and directions", norm_colors())
    print("Nonrational lifted pairs", lift_pairs())
    print("Prescribed signs", prescribed_signs())
    print("Two-plane target counts", two_planes())
    print("Cyclic middle digits", cyclic())
    print("Rank tests", zero_diagonal())
    print("Bin tests", bins())
    print("Transfer tests", transfer(100, 25, 25) + transfer(100, 1, 9))
    print("Row doubling tests", transfer(40, 8, 2))
    pairs, edges, mult, largest = orbit_test()
    print("Ordered low pairs", pairs, "distinct edge templates", edges)
    print("Multirow pieces", mult, "maximum length", largest)
