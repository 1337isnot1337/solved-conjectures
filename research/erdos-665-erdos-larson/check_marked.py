from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import combinations


def matching(v):
    if not v:
        yield ()
    else:
        for j in range(1, len(v)):
            for rest in matching(v[1:j] + v[j + 1 :]):
                yield ((v[0], v[j]),) + rest


def check(q):
    k = (q + 2) // 2
    a = q // 2
    D = q * (q - 2) // 2
    A = tuple(range(q + 2))
    M = tuple((v, v + 1) for v in A[::2])
    singles = Counter()
    pairs = Counter()
    joint = defaultdict(lambda: [F(0), F(0)])
    blanks = Counter()
    groups = defaultdict(list)
    for m in matching(A):
        j = sum(e in M for e in m)
        d = sum(
            n == 2
            for z, n in Counter(
                (x // 2, y // 2) for x, y in m if x // 2 != y // 2
            ).items()
        )
        groups[j, d].append(m)
    count_double = 2 if k == 4 else 1
    double_mass = F(k * (k - 1), count_double)
    masses = {
        (1, 0): F(k * (q - 2)),
        (0, count_double): double_mass,
        (0, 0): F(q * q, 2) - double_mass,
    }

    def add(ms, mass, nb, nd):
        w = mass / len(ms)
        bprob = F(nb, a)
        dprob = F(nd, D)
        for key, p in [
            ("B", bprob),
            ("D", dprob),
            ("BB", F(nb * (nb - 1), a * (a - 1))),
            ("BD", bprob * dprob),
            ("DD", F(nd * (nd - 1), D * (D - 1))),
        ]:
            blanks[key] += mass * p
        for m in ms:
            if m != M:
                assert sum(e in M for e in m) + nb == 1
            for e in m:
                singles[e] += w
                joint[e][0] += w * bprob
                joint[e][1] += w * dprob
            for e, f in combinations(sorted(m), 2):
                pairs[e, f] += w

    add([M], F(1), a, 0)
    for (j, d), mass in masses.items():
        add(groups[j, d], mass, 1 - j, a - 1 + j)
    all_edges = list(combinations(A, 2))
    for e in all_edges:
        assert singles[e] == q - 1 and joint[e] == [1, 1]
    for e, f in combinations(all_edges, 2):
        assert pairs[e, f] == (not set(e).intersection(f))
    assert blanks == {"B": q + 1, "D": q + 1, "BB": 1, "BD": 1, "DD": 1}
    print(
        q,
        len(all_edges),
        len(pairs),
        "disjoint secant-pair equations",
        sum(len(groups[g]) for g in masses),
        "nonpinned matchings",
    )


for q in (6, 8, 10):
    check(q)
