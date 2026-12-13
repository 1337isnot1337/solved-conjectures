"""Finite checks for the AFKK counterexample. Python 3.12, standard library.

The small graphs test the construction, not the asymptotic probability claim.
The last check uses integer identities for the infinite series and bounds.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def value(t, x):
    a, b, c = t
    return a + b*x + c*x*x


def prescribed(t, group):
    a, b, c = t
    return (a, b) if group == 0 else (a + group*b, c)


def compatible(x, left, y, right):
    if x > y:
        return compatible(y, right, x, left)
    if x == y:
        return left == right
    if x == 0:
        return right[0] == left[0] + y*left[1]
    return left[1] == right[1]


def independence_number(edges, allowed):
    """Exact include/exclude search. A greedy clique cover bounds each branch."""
    best = 0

    def search(mask, size):
        nonlocal best
        best = max(best, size)
        order = []
        left = mask
        groups = 0
        while left:
            groups += 1
            clique = left
            while clique:
                bit = clique & -clique
                v = bit.bit_length()-1
                order.append((v, groups))
                left ^= bit
                clique &= edges[v]
        for v, bound in reversed(order):
            if size + bound <= best:
                return
            mask ^= 1 << v
            search(mask & ~edges[v], size+1)

    search(allowed, 0)
    return best


def graph_test(m, k, s, seed):
    """Use q=2 and a copy graph consisting of k disjoint edges."""
    rng = Random(seed)
    fields = range(2)
    polynomials = list(product(fields, repeat=3))
    labels = [list(product(range(x+2), fields)) for x in range(m+1)]
    accepted = set()
    def extend(prefix):
        y = len(prefix)
        if y == len(labels):
            accepted.add(prefix)
            return
        for lab in labels[y]:
            if all(compatible(x, left, y, lab) for x, left in enumerate(prefix)):
                extend(prefix+(lab,))

    extend(())
    assert accepted == {tuple(prescribed(t, x) for x in range(m+1))
                        for t in polynomials}

    # Materialize the actual graph without referring to the target polynomial.
    edges = []

    def vertex():
        edges.append(0)
        return len(edges)-1

    def join(u, v):
        edges[u] |= 1 << v
        edges[v] |= 1 << u

    copies = {}
    for t in polynomials:
        copies[t] = []
        for _ in range(k):
            a, b = vertex(), vertex()
            join(a, b)
            copies[t].append(((a, rng.randint(1, m)), (b, rng.randint(1, m))))
    slots = [(vertex(), x, i, lab)
             for x in range(m+1) for i in range(k)
             for lab in labels[x] for _ in range(s)]
    for (v, x, i, lab), (w, y, j, other) in combinations(slots, 2):
        if (x, i) == (y, j) or not compatible(x, lab, y, other):
            join(v, w)
    for t, pairs in copies.items():
        for pair in pairs:
            for u, mark in pair:
                for v, x, _, (d, c) in slots:
                    if x == mark and d+c*x*x == value(t, x):
                        join(u, v)

    full = (1 << len(edges))-1
    bound = (len(polynomials)+m)*k
    assert independence_number(edges, full) <= bound
    targets = 0
    for target in polynomials:
        # The neighbors among copy vertices must be exactly the marked agreements.
        chosen = [v for v, x, i, lab in slots if lab == prescribed(target, x)]
        for t, pairs in copies.items():
            for pair in pairs:
                for u, mark in pair:
                    blocked = any(edges[u] >> v & 1 for v in chosen)
                    assert blocked == (value(t, mark) == value(target, mark))
        erased = sum(1 << u for pair in copies[target] for u, _ in pair)
        others_work = all(any(value(t, x) != value(target, x) for _, x in pair)
                          for t, pairs in copies.items() if t != target for pair in pairs)
        if others_work:
            assert independence_number(edges, full ^ erased) == bound
            targets += 1
    return len(edges), targets


def thinning_test():
    # For one K2 and m=3 enumerate all marks and retention outcomes at p=1/2.
    # Check the entire survivor distribution for each distinct ordered pair.
    labels = list(product(range(2), repeat=3))
    cases = 0
    for p, t in product(labels, repeat=2):
        if p == t:
            continue
        hits = [value(p, x) == value(t, x) for x in (1, 2, 3)]
        assert sum(hits) <= 2
        law = [0]*4
        for a, b, r, u in product(range(3), range(3), range(2), range(2)):
            law[(r and not hits[a]) + 2*(u and not hits[b])] += 1
            cases += 1
        kept = 3-sum(hits)
        lost = 6-kept
        assert law == [lost*lost, kept*lost, kept*lost, kept*kept]
    return cases


def differences(f, degree):
    vals = [f(i) for i in range(degree+2)]
    row = []
    while len(vals) > 1:
        row.append(vals[0])
        vals = [b-a for a, b in zip(vals, vals[1:])]
    assert vals == [0]
    return row


def arithmetic():
    def f(i):
        return (i+8)**3 * (4*i*(i+1)+1)**2

    ds = differences(f, 7)
    assert all(f(i) == sum(d*comb(i, k) for k, d in enumerate(ds))
               for i in range(30))
    numerator = 2*sum(ds)-f(0)
    assert numerator == 12_471_466
    bound = 2049 + Fraction(5*numerator, 2**16)
    assert bound < 4096
    # Nonnegative coefficients in the binomial basis at j-1 certify j >= 1.
    h = lambda j: (j+8)**3
    gaps = [
        lambda j: 2*h(j-1)-h(j)-12*(j+16)-1,
        lambda j: h(j)-1-(2*j*j+56*j+40),
        lambda j: 2*j*j+56*j+40-((j-1)*49+3*j*(j-1)//2+2*(j+16)+2*(2*j+3)),
    ]
    for gap in gaps:
        assert min(differences(lambda i: gap(i+1), 3)) >= 0
    return bound


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("Bound on p times order / independence number", arithmetic())
    print("Two-vertex thinning outcomes", thinning_test())
    totals = []
    for args in [(3, 1, 1, 13), (3, 2, 1, 29), (4, 1, 2, 43), (7, 2, 1, 101)]:
        n, checked = graph_test(*args)
        print("Graph order", n, "feasible targeted deletions", checked)
        totals.append(checked)
    assert sum(totals) > 0
