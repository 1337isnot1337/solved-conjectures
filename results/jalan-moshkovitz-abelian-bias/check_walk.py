"""Finite exact checks for the amplification, including its collision conditions."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, prod


def require(ok, evidence):
    if not ok:
        raise ArithmeticError(evidence)


def check_schedule():
    word = []
    for j in range(7):
        word = word + [2 * j, 2 * j + 1] + word
    intervals = 0
    for i in range(len(word)):
        counts = Counter()
        for j in range(i, len(word)):
            counts[word[j]] += 1
            if j > i:
                require(any(counts[word[k]] == counts[word[k+1]] == 1
                            for k in range(i, j)), (i, j))
                intervals += 1
    expansions = 0
    for t in range(1, 16):
        for term in product((0, 1), repeat=t):
            # 1 means projection, 0 means remainder.
            projected = [j for j, x in enumerate(term) if x] + [t]
            cost = projected[0]
            run = 0
            for i, j in zip(projected, projected[1:]):
                if i + 1 == j:
                    run += 1
                else:
                    cost += 4 * (run // 2) + j - i + 3
                    run = 0
            cost += 4 * (run // 2)
            require(cost >= t-1, (term, cost))
            expansions += 1
    print("Contiguous intervals:", intervals, "projection terms:", expansions)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e-b*f-c*g-d*h, a*f+b*e+c*h-d*g,
            a*g-b*h+c*e+d*f, a*h+b*g-c*f+d*e)


def inverse(x):
    a, b, c, d = x
    return (a, -b, -c, -d)


def generators(p):
    t = isqrt(p)
    odds = range(1, t+1, 2)
    evens = range(-2*(t//2), t+1, 2)
    return [x for x in product(odds, evens, evens, evens)
            if sum(v*v for v in x) == p]


def project(x, q):
    w = pow(next(a % q for a in x if a % q), -1, q)
    return tuple(a*w % q for a in x)


def update_labels(p, moduli):
    g = generators(p)
    require(len(g) == p + 1 and all(inverse(x) in g for x in g), p)
    labels = [mul(x, y) for x, y in product(g, repeat=2) if inverse(x) != y]
    for q in moduli:
        require(len({project(x, q) for x in labels}) == p*(p+1), (p, q))
    return labels


def reduced_returns(p, moduli, depth):
    g = generators(p)
    unit = (1, 0, 0, 0)
    layer = [(unit, unit)]
    total = 0
    for n in range(depth+1):
        for x, _ in layer:
            require(sum(a*a for a in x) == p**n, (p, n))
            # Test simultaneous scalar congruence against the single level.
            test = all(not any(project(x, q)[1:]) for q in moduli)
            require(test == all(a % (2 * prod(moduli)) == 0 for a in x[1:]), x)
            total += 1
        if n < depth:
            layer = [(mul(x, y), y) for x, last in layer for y in g
                     if inverse(last) != y]
    return total


def signed_root_count(n):
    if n < 0 or isqrt(n)**2 != n:
        return 0
    return 1 if n == 0 else 2


def check_trace():
    # Use the diagonal of the Chebyshev recurrence, never the dimension of a
    # modular form space. Compare directly with weighted sums of four squares.
    p = 5
    unit = (1, 0, 0, 0)
    g = generators(p)
    ncases = 0
    for q in (13, 17):
        graph, stack = {}, [unit]
        while stack:
            x = stack.pop()
            if x in graph:
                continue
            graph[x] = [project(mul(x, y), q) for y in g]
            stack += graph[x]
        order = q * (q*q - 1)
        if pow(p, (q - 1) // 2, q) == 1:
            order //= 2
        require(len(graph) == order, q)
        older, values = {}, {unit: 1}
        for j in range(10):
            target = p**j
            width = isqrt(target) // (2*q)
            squares = Counter((2*q*k)**2 for k in range(-width, width + 1))
            pairs = Counter()
            for (a, u), (b, v) in product(squares.items(), repeat=2):
                if a+b <= target:
                    pairs[a+b] += u*v
            direct = sum(u*v*signed_root_count(target-a-b)
                         for (a, u), (b, v) in product(pairs.items(), squares.items()))
            require(direct == 2 * values.get(unit, 0), (p, q, j, direct))
            newer = {x: sum(values.get(y, 0) for y in ns) - p*older.get(x, 0)
                     for x, ns in graph.items()}
            older, values = values, newer
            ncases += 1
    print("Prime-level trace comparisons:", ncases)


def check_words():
    moduli = (13, 17)
    labels = update_labels(5, moduli)
    n = reduced_returns(5, moduli, 6)
    count = len(labels)*len(moduli)
    for p, primes in ((13, (29, 37, 41)), (17, (37, 41)), (29, (61, 73))):
        count += len(update_labels(p, primes)) * len(primes)
    # On observing the successive coordinates one can recover all labels,
    # even though register zero is used twice and the updates need not commute.
    schedule = (0, 1, 0)
    start = ((1, 0, 0, 0), (1, 0, 0, 0))
    observations = set()
    for path in product(labels, repeat=len(schedule)):
        state, sequence = start, []
        for i, g in zip(schedule, path):
            state = tuple(project(mul(x, g), q) for x, q in zip(state, moduli))
            sequence.append(state[i])
        observations.add(tuple(sequence))
    require(len(observations) == len(labels)**len(schedule), len(observations))
    print("Register images:", count, "reduced words:", n,
          "distinct observations:", len(observations))


def interval_count(lo, hi, c, r, g):
    """How many lo <= z < hi solve c*z = r (mod g)?"""
    a = gcd(g, c)
    if r % a:
        return 0
    modulus = g // a
    z = ((r // a) * pow(c // a, -1, modulus)) % modulus
    return (hi - 1 - z) // modulus - (lo - 1 - z) // modulus


def avoid(moduli, words):
    # A small family of records with variables occurring twice in sums.
    a = [0] * len(moduli)
    for i, m in enumerate(moduli):
        if m % 2 == 0:
            a[i] = m // 2
            break
    a = tuple(a)
    zero = tuple(0 for _ in moduli)
    nvar = max(map(max, words)) + 1
    rows = [tuple(int(i in record) for i in range(nvar)) for record in words]
    offsets = [tuple((i*i + j) % m for j, m in enumerate(moduli))
               for i in range(len(words))]
    equations = []
    for i, j in combinations(range(len(words)), 2):
        for sign, rhs in ((-1, zero), (-1, a), (1, zero)):
            coeff = [x+sign*y for x, y in zip(rows[i], rows[j])]
            require(any(abs(c) == 1 for c in coeff), (i, j))
            r = [v-x-sign*y for v, x, y in zip(rhs, offsets[i], offsets[j])]
            equations.append((coeff, r))
    if a == zero:
        equations += [(row, [-v for v in o]) for row, o in zip(rows, offsets)]

    box = [[(0, m) for m in moduli] for _ in range(nvar)]
    def probability(term):
        coeff, r = term
        value = Fraction(1)
        for j, m in enumerate(moduli):
            residual, g = r[j], m
            interval = None
            for i, c in enumerate(coeff):
                low, high = box[i][j]
                if high == low + 1:
                    residual -= c*low
                elif (low, high) == (0, m):
                    g = gcd(g, c)
                else:
                    require(interval is None, (i, j))
                    interval = low, high, c
            low, high, c = interval or (0, 1, 0)
            hits = interval_count(low, high, c, residual, g)
            value *= Fraction(hits*g, (high-low)*m)
        return value

    current = sum(map(probability, equations))
    require(current == Fraction(len(equations), prod(moduli)) < 1, current)
    for i, j in product(range(nvar), range(len(moduli))):
        while True:
            lo, hi = box[i][j]
            if hi-lo == 1:
                break
            mid = (lo+hi)//2
            box[i][j] = (lo, mid)
            left = sum(map(probability, equations))
            box[i][j] = (mid, hi)
            right = sum(map(probability, equations))
            require((mid-lo)*left+(hi-mid)*right == (hi-lo)*current, (i, j))
            if left <= right:
                box[i][j] = (lo, mid)
            current = min(left, right)
    require(current == 0, moduli)
    values = [tuple((o[j]+sum(box[i][j][0] for i in w)) % m
                    for j, m in enumerate(moduli)) for o, w in zip(offsets, words)]
    return values, a


def check_pairs():
    for g in range(1, 17):
        for c, r in product((-2, -1, 0, 1, 2), range(g)):
            for lo, hi in ((0, g), (2, 9), (4, 16)):
                want = sum((c*z-r) % g == 0 for z in range(lo, hi))
                require(interval_count(lo, hi, c, r, g) == want, (g, c, r))
    words = list(product((0, 1), (2, 3), (4, 5)))
    n, fixed = 0, 0
    for mods in ((2,)*11, (4,)*6, (3,)*7, (4, 4, 8, 16), (2, 2, 4, 4, 32)):
        vals, a = avoid(mods, words)
        points = []
        for x in vals:
            neg = tuple(-z % m for z, m in zip(x, mods))
            if x == neg:
                fixed += 1
                points.extend([x, tuple((z+v) % m for z, v, m in zip(x, a, mods))])
            else:
                points.extend([x, neg])
        require(len(set(points)) == 2*len(words), mods)
        require({tuple(-z % m for z, m in zip(x, mods)) for x in points}
                == set(points), mods)
        n += len(points)
    require(0 < fixed < n//2, fixed)
    print("Distinct symmetric points:", n, "self-inverse inputs:", fixed)


if __name__ == "__main__":
    check_schedule()
    check_trace()
    check_words()
    check_pairs()
