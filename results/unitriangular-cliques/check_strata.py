"""Direct checks in dimension five, independent of the general estimates."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product


def multiply(x, y, q):
    """The ten entries in order 12,23,34,45,13,24,35,14,25,15."""
    a, b, c, _, e, f, _, h, _, _ = x
    _, B, C, D, _, F, G, _, I, _ = y
    return (0, 0, 0, 0, a*B % q, b*C % q, c*D % q,
            (a*F + e*C) % q, (b*G + f*D) % q, (a*I + e*G + h*D) % q)


def stratum(x, q):
    p = x
    for d in range(1, 6):
        if not any(p):
            return d, "regular" if d == 5 else "smaller"
        if d == 3 and not any(multiply(p, x, q)):
            return 4, "boundary" if p[7] or p[8] else "interior"
        p = multiply(p, x, q)
    raise AssertionError("not nilpotent")


def commute(x, y, q):
    return multiply(x, y, q) == multiply(y, x, q)


def check_counts(q):
    strata = defaultdict(list)
    for x in product(range(q), repeat=10):
        strata[stratum(x, q)].append(x)
    assert len(strata[5, "regular"]) == (q-1)**4 * q**6
    assert len(strata[4, "boundary"]) == 2*(q-1)**3 * q**6
    assert len(strata[4, "interior"]) == (2*q+1)*(q-1)**3 * q**5
    assert sum(map(len, strata.values())) == q**10
    print(f"F_{q} counts", {k: len(v) for k, v in sorted(strata.items())})
    return strata


def check_top(strata):
    """Build the whole commuting graph of the two top indices over F_2."""
    kind = {x: k for (d, k), xs in strata.items() if d >= 4 for x in xs}
    neighbors = {x: {x} for x in kind}
    for x, y in combinations(kind, 2):
        if commute(x, y, 2):
            assert kind[x] == kind[y]
            neighbors[x].add(y)
            neighbors[y].add(x)

    triples = list(product(range(2), repeat=3))

    def paired(i, j):
        u, v, w = triples[i]
        s, t, z = triples[j]
        return (w-z+u*t-v*s) % 2 == 0

    alpha = max(k for k in range(9) if any(
        all(not paired(i, j) for i, j in combinations(subset, 2))
        for subset in combinations(range(8), k)))
    assert alpha == 4

    unseen = set(kind)
    counts = Counter()
    while unseen:
        root = unseen.pop()
        comp = {root}
        stack = [root]
        while stack:
            more = neighbors[stack.pop()] & unseen
            stack.extend(more)
            comp.update(more)
            unseen.difference_update(more)
        counts[kind[root]] += 1
        if kind[root] != "interior":
            assert len(comp) == 8 and all(neighbors[x] == comp for x in comp)
            continue
        # Vertices with identical closed neighborhoods form one class.
        classes = defaultdict(list)
        for x in comp:
            classes[frozenset(neighbors[x])].append(x)
        assert len(classes) == 8 and all(len(c) == 4 for c in classes.values())
        reps = [c[0] for c in classes.values()]
        pairs = [(i, j, reps[j] in neighbors[reps[i]])
                 for i, j in combinations(range(8), 2)]
        assert any(all(paired(p[i], p[j]) == edge for i, j, edge in pairs)
                   for p in permutations(range(8)))
    assert counts == {"regular": 8, "boundary": 16, "interior": 5}
    print("F_2 components", dict(sorted(counts.items())),
          "maximum on the top two indices", 8 + 16 + 5*alpha)


def action(x, t):
    """Apply the matrix over F_2 to the column encoded by t, low bit first."""
    a, b, c, d, e, f, g, h, i, j = x
    v, w, y, z = ((t >> k) & 1 for k in range(1, 5))
    return ((a*v ^ e*w ^ h*y ^ j*z) | ((b*w ^ f*y ^ i*z) << 1)
            | ((c*y ^ g*z) << 2) | ((d*z) << 3))


def plus(x, y):
    return tuple(a ^ b for a, b in zip(x, y))


def check_smaller(strata):
    """Build every S_X over F_2 and check all intersections."""
    matrices = [x for xs in strata.values() for x in xs]
    image = {x: {action(x, t) for t in range(32)} for x in matrices}
    kernel = {x: {t for t in range(32) if not action(x, t)} for x in matrices}
    into_E = [x for x in matrices if image[x] <= {0, 1}]
    last_column = [x for x in matrices if set(range(16)) <= kernel[x]]
    owners = defaultdict(set)
    cases = Counter()
    for (d, _), xs in strata.items():
        if not 2 <= d <= 3:
            continue
        for x in xs:
            h, k = image[x], kernel[x]
            w1 = {w for w in into_E if h <= kernel[w]}
            if len(k) == 4:
                case = 1
                w2 = {w for w in last_column if image[w] <= k}
                space = {plus(a, b) for a in w1 for b in w2}
                assert len(space) == 8
            elif 1 in h:
                case = 2
                space = w1
                assert len(space) == len(k)
            else:
                case = 3
                space = {w for w in w1 if k <= kernel[w]}
                assert len(space) == len(h & k)
            cases[case] += 1
            polynomials = {x}
            if d == 3:
                polynomials.add(plus(x, multiply(x, x, 2)))
            for f, w in product(polynomials, space):
                y = plus(f, w)
                if len(image[y]) == len(h):
                    assert stratum(y, 2)[0] == d
                    owners[y].add(x)
            assert x in owners[x]
    assert set(cases) == {1, 2, 3}
    for family in owners.values():
        assert all(commute(x, y, 2) for x, y in combinations(family, 2))
    print("F_2 smaller-index cases", dict(sorted(cases.items())),
          "all common owners commute")


if __name__ == "__main__":
    binary = check_counts(2)
    check_top(binary)
    check_smaller(binary)
    check_counts(3)
