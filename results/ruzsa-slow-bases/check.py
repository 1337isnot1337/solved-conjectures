"""Small exact arithmetic checks for the two-sided stability proof.

Run with Python 3.12 or later. No randomness, third-party libraries or
assert statements. The dimensions are deliberately too small to test any
asymptotic claim. These checks compare identities by different computations.
"""

from collections import Counter, defaultdict
from itertools import product


def check(condition, context):
    if not condition:
        raise ArithmeticError(context)


def plane(p, s, lam):
    """Compare a direct convolution with the labelled discriminant count."""
    labels = range(2, s + 2)
    pts = [(x, lam * x * x * pow(u, -1, p) % p)
           for x in range(1, p) for u in labels]
    counts = Counter(((x + X) % p, (y + Y) % p)
                     for (x, y), (X, Y) in product(pts, repeat=2))
    chi = [pow(a, (p - 1) // 2, p) for a in range(p)]
    chi = [x if x != p - 1 else -1 for x in chi]
    inverse = pow(lam, -1, p)
    for a, b in product(range(p), repeat=2):
        total = 0
        for u, v in product(labels, repeat=2):
            total += 1 + chi[u * v % p] * chi[((u + v) * b * inverse - a*a) % p]
            # Exclude roots with a zero first or second horizontal coordinate.
            total -= (b * v - lam * a*a) % p == 0
            total -= (b * u - lam * a*a) % p == 0
            total += (a, b) == (0, 0)
        check(total == counts[a, b], ("plane", p, a, b))
    check((0, 0) not in counts and len(counts) == p*p - 1, ("support", p))

    repeated = 0
    for i, j, k in product(labels, repeat=3):
        l = i + j - k
        if l not in labels or sorted((i, j)) == sorted((k, l)):
            continue
        if i == j or k == l:
            repeated += 1
        else:
            check(len({i, j, k, l}) == 4, ("shifts", i, j, k, l))
    check(0 < repeated <= 2 * s*s, ("diagonal count", s))

    # Carry correction to a cyclic group, with overlap removed as for a set.
    E = {(x + p*y - shift) % (p*p) for x, y in pts + [(0, 0)]
         for shift in (0, p)}
    cyclic = Counter((x + y) % (p*p) for x, y in product(E, repeat=2))
    check(len(cyclic) == p*p, ("cyclic coverage", p))
    check(max(cyclic.values()) <= 8 * (max(counts.values()) + 2), ("cyclic", p))
    return p*p, repeated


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
            rhs = n // L - e + C[a] - (u - C[b]) % P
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
    # One bit selects the ordinary sum from the congruence of equation (4).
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
    """Rebuild the weighted edge templates for two finite masks."""
    R, p, aux = 8, 7, 9
    W, L = R*p*p, R*p*p*aux
    E = (0, 1, 2, 3, 6)
    # Sides use different linear coefficients and live shift tables.
    def choices(side):
        return [(x, ((3 + side) * x + 2 * x*x * pow(u, -1, p)) % p,
                 u, (e + (2 + side)*x + side*u) % aux)
                for x in range(1, p) for u in (2, 3) for e in E]

    def add_row(i, point):
        x, y, u, a = point
        h = (x + i * 3 + 2**(i % 2)) % p
        v = (y + i * 5 + 2**(i % 2)) % p
        l = h + p*v
        l += p*p * ((i - l) * pow(p*p, -1, R) % R)
        l += W * ((a - l) * pow(W, -1, aux) % aux)
        return l, (i, u, 3*h // p, 3*v // p), (i, h, v)

    def direct_side(side):
        # Independent enumeration by residue instead of by point and row.
        for l in range(L):
            i = l % R
            h, v = l % p, (l // p) % p
            x = (h - i*3 - 2**(i % 2)) % p
            y = (v - i*5 - 2**(i % 2)) % p
            for u in (2, 3):
                if x and ((y - (3 + side)*x)*u - 2*x*x) % p == 0:
                    if (l - (2 + side)*x - side*u) % aux in E:
                        key = (i, u, 3*h // p, 3*v // p)
                        yield l, key

    # A high edge is generated by the two keys and the shift of its index sum.
    # Assign different cutoffs by target, thereby testing both directions,
    # equality, zero and saturation in a single pass through all low pairs.
    cutoffs = ((0, 0), (6, 6), (3, 1), (0, 2), (5, 6), (5, 4), (2, 2))
    expected = Counter()
    for (a, ka), (b, kb) in product(direct_side(0), direct_side(1)):
        e, target = divmod(a+b, L)
        v1, v2 = cutoffs[target % len(cutoffs)]
        ca, cb = (pow(R*aux, -1, p*p) * (u // (p*p)) % (p*p) for u in (a, b))
        shift = ca % (2**v1) + cb % (2**v2) - e
        expected[target, ka, kb, shift] += 1

    # Enumerate orbits, subdividing by the actual carry-compatible target.
    # No initial low representative is part of the reconstructed key.
    groups = defaultdict(list)
    for i, k in product(range(R), repeat=2):
        groups[i+k, i % 2].append((i, k))
    masks = [{point: [add_row(i, point) for i in range(R)]
              for point in choices(side)} for side in (0, 1)]
    mult = 0
    largest = 0
    for left, right in product(masks[0].values(), masks[1].values()):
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
    check(mult > 0 and largest >= 3, "no nontrivial orbit")
    return R*R * len(masks[0])*len(masks[1]), len(expected), mult, largest


def shifted_guard_tests():
    """Compare integer enumeration and ordered solution at a change of state."""
    rows = 8
    primes = 3, 5, 7
    length = rows * 9 * 25 * 49
    periods = {3: 2, 5: 3, 7: 5}
    # One nonzero labelled parabola per factor, with a different linear map
    # at each. The small periods only test identities, not phase estimates.
    def point(p, x):
        return x, (x*x + (p-2)*x) % p

    def digit_shift(p, i):
        phase = 2**(i % periods[p])
        return (2*i + phase) % p, (i + phase) % p

    def table(p, i):
        a, b = digit_shift(p, i)
        return [(((x+a) % p + p*((y+b) % p)), (x, y))
                for x, y in (point(p, x) for x in range(1, p))]

    def shift(mode, side, p, points):
        if p == 3 or (p == 5 and mode != "live"):
            return 0
        x, y = points[0]
        value = 8*x + 7*y + 3*x*y + 6*side
        if mode == "ordinary":
            u, v = points[1]
            value += u*u + 5*v + 7*u*y
        return value % (p*p)

    def direct(mode, side):
        for a in range(length):
            i = a % rows
            points = []
            for p in primes:
                residue = (a - shift(mode, side, p, points)) % (p*p)
                d, e = digit_shift(p, i)
                x, y = (residue % p - d) % p, (residue // p - e) % p
                if x == 0 or (x, y) != point(p, x):
                    break
                points.append((x, y))
            else:
                yield a

    def combine(residues):
        total = 0
        for m, x in zip((rows, 9, 25, 49), residues, strict=True):
            factor = length // m
            total += x * factor * pow(factor, -1, m)
        return total % length

    # Add one prime at a time. The target and the earlier solutions give
    # the shift on each side before the new common equation is solved.
    by_sum = {}
    for p in primes:
        for i, j in product(range(rows), repeat=2):
            by_sum[p, i, j] = defaultdict(list)
            for (a, x), (b, y) in product(table(p, i), table(p, j)):
                by_sum[p, i, j][(a+b) % (p*p)].append((a, x, b, y))

    def solve(n, modes, i, j, left, right, X, Y):
        if len(X) == 3:
            yield combine(left), combine(right)
            return
        p = primes[len(X)]
        u = shift(modes[0], 0, p, X)
        v = shift(modes[1], 1, p, Y)
        target = (n-u-v) % (p*p)
        for a, x, b, y in by_sum[p, i, j][target]:
            yield from solve(n, modes, i, j, left+[a+u], right+[b+v],
                             X+[x], Y+[y])

    cases = [("ordinary", "detached"), ("detached", "live"),
             ("live", "live")]
    checked = 0
    for modes in cases:
        expected = set(product(direct(modes[0], 0), direct(modes[1], 1)))
        checked += len(expected)
        check(len(expected) == (rows*2*4*6)**2, modes)
        # A given row sum and target modulo the first prime determine the
        # first equations. It suffices to enumerate nonempty target classes.
        targets = {(a+b) % length for a, b in expected}
        for n, i in product(targets, range(rows)):
            j = (n-i) % rows
            for a, b in solve(n, modes, i, j, [i], [j], [], []):
                check((a+b) % length == n, (modes, n, a, b))
                expected.remove((a, b))
        check(not expected, ("missed pairs", modes))
    return checked


def frequency_classes():
    """Check the product-support harmonic bound by exact integer counts."""
    from math import gcd
    moduli = 9, 25, 49
    length = 9 * 25 * 49
    seen = defaultdict(set)
    for a in range(1, length):
        F = 1
        for m in moduli:
            if a % m:
                F *= m
        check(a % (length // F) == 0, ("frequency support", a, F))
        seen[F].add(a)
    checked = 0
    for F, frequencies in seen.items():
        multiples = set(range(length // F, length, length // F))
        for step in (1, 11, -17, 128):
            check(gcd(length, step) == 1, step)
            transformed = {a * step % length for a in frequencies}
            check(frequencies == transformed <= multiples, (F, step))
            checked += len(transformed)
    check(len(seen) == 7, len(seen))
    return checked



if __name__ == "__main__":
    fields = [plane(p, s, 3) for p, s in ((17, 6), (29, 7), (43, 8))]
    print("Plane and cyclic targets each", sum(n for n, _ in fields))
    print("Nonpermutation quadruples with a diagonal", sum(n for _, n in fields))
    print("Bin tests", bins())
    print("Transfer tests", transfer(100, 25, 25) + transfer(100, 1, 9))
    pairs, edges, mult, largest = orbit_test()
    print("Ordered low pairs", pairs, "distinct edge templates", edges)
    print("Multirow pieces", mult, "maximum length", largest)
    print("Pairs across guard states", shifted_guard_tests())
    print("Frequency checks", frequency_classes())
