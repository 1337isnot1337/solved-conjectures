"""Exact spot checks for the random-cluster argument. No packages required."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def subsets(edges, p):
    for flags in product((0, 1), repeat=len(edges)):
        count = sum(flags)
        yield ([e for f, e in zip(flags, edges) if f],
               p**count * (1-p)**(len(edges)-count))


def components(vertices, edges):
    cc = [{v} for v in vertices]
    for u, v in edges:
        a = next(x for x in cc if u in x)
        b = next(x for x in cc if v in x)
        if a is not b:
            a.update(b)
            cc.remove(b)
    return cc


def coefficient(x, c, marks):
    # Allow genuinely set-dependent boundary coefficients.
    return Q(len(x)-2, len(x)+1) if x & marks else c


def root_sum(vertices, edges, p, c, z, marks):
    result = [Q(0), Q(0)]
    w = Q(0)
    derivative = Q(0)
    for a, weight in subsets(edges, p):
        cc = components(vertices, a)
        vals = [(len(x), coefficient(x, c, marks)) for x in cc]
        val = weight * prod(1+u*z**s for s, u in vals)
        w += val
        derivative += val * sum(u*s*z**(s-1)/(1+u*z**s) for s, u in vals)
        x = next(x for x in cc if 0 in x)
        other = val / (1+coefficient(x, c, marks)*z**len(x))
        result[0] += other
        result[1] += other * z**len(x)
    return result, w, derivative


def deletion(vertices, edges, p, c, z, marks):
    b = 1-p
    neighbors = {v if u == 0 else u for u, v in edges if 0 in (u, v)}
    edges = [e for e in edges if 0 not in e]
    out = [Q(0), Q(0)]
    for a, weight in subsets(edges, p):
        vals = []
        for x in components(vertices-{0}, a):
            k = len(x & neighbors)
            u = coefficient(x, c, marks)
            vals.append((len(x), b**k*u, u+b**(-k)-1))
        out[0] += weight * prod(1+u*z**s for s, u, _ in vals)
        out[1] += (weight * z * b**len(neighbors)
                   * prod(1+v*z**s for s, _, v in vals))
    return out


def finite_checks():
    cases = [
        (3, [(0, 1), (1, 2), (2, 0)]),
        (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        (4, [(i, j) for i in range(4) for j in range(i)]),
        (6, [(0, 1), (0, 2), (0, 3), (2, 4), (1, 5)]),
    ]
    tests = 0
    for n, edges in cases:
        v = set(range(n))
        for p, c, z in product([Q(1, 3), Q(4, 5)],
                               [Q(-1), Q(-2, 3), Q(1, 16), Q(1)],
                               [Q(1, 4), Q(5, 6)]):
            for marks in (set(), {n-1}):
                pair, w, derivative = root_sum(v, edges, p, c, z, marks)
                assert pair == deletion(v, edges, p, c, z, marks)
                tests += 1
                if marks:
                    continue
                rhs = Q(0)
                for i in range(n):
                    swap = {0: i, i: 0}
                    moved = [(swap.get(u, u), swap.get(t, t)) for u, t in edges]
                    den, num = deletion(v, moved, p, c, z, set())
                    assert den + c*num == w
                    rhs += c*num/(z*(den+c*num))
                assert derivative == w*rhs
                if n == 6:
                    f = lambda t: ((1-p)*(1+c*t)+p*t)/(1+(1-p)*c*t)
                    assert pair[1]/pair[0] == z*f(z*f(z))**2*f(z)
    print(tests, "root deletions, including reconnections and marked sets")
    print(tests//2, "full component derivative identities")


def scalar_checks():
    count = 0
    for d, w, c, t in product(range(2, 10),
                               [Q(1, 5), Q(1), Q(9)],
                               [Q(-1), Q(-3, 4), Q(1, 16), Q(1, 2), Q(1)],
                               [Q(1, 5), Q(1, 2), Q(5, 6)]):
        q = 1+c
        a, b = 1+w+c*t, 1+(w+c)*t
        j = (1+c*t)**2+w*(1+c*t*t)
        assert j == a+c*t*b
        u = a**d+c*b**d
        du = d*c*(a**(d-1)+(w+c)*b**(d-1))
        assert du*j-d*c*b*u == d*c*w*(q+w)*(b**(d-1)-t*a**(d-1))
        z = t*(a/b)**(d-1)
        assert a**d+c*z*b**d == a**(d-1)*j
        assert d*c*(a**(d-1)+(w+c)*z*b**(d-1)) == d*c*b*a**(d-1)
        if c > 0:
            assert (q+w)*(1+c*t)**2+w*c*(1-t)**2 == q*j
            assert (q+w)*(1+c*t)+w*c*(1-t) == q*a
            assert (q+w)*(1+c*t)-w*(1-t) == q*b
        count += 1
    print(count, "rational parameter sets for derivatives and substitutions")
    c = Q(1, 16)
    q = 1+c
    angular = (c**2+1/c)/q**2
    assert angular == Q(4097, 289) > 4*q == Q(17, 4)
    print("Degree-four angular value", angular, "exceeds", 4*q)


def signed_checks():
    """Sections 1 to 6. Enumerate the signed sums before any cancellation."""
    graphs = [
        [(0, 1), (0, 2), (2, 3)],
        [(0, 1), (1, 2), (2, 3), (3, 0)],
        [(u, v) for u in range(4) for v in range(u)],
    ]
    vertices = set(range(4))
    count = 0
    for edges, x, w, z in product(graphs, [Q(0), Q(1, 2), Q(9, 10)],
                                   [Q(1, 2), Q(5)], [Q(1, 3), Q(9, 10)]):
        c = (x-1)*w-1
        a, b = (w+c)/c, 1/(1+w)
        neighbors = {u+v for u, v in edges if 0 in (u, v)}
        rest = [e for e in edges if 0 not in e]
        data = [(w**len(f), components(vertices, f)) for f, _ in subsets(edges, Q(1, 2))]
        for mark in (Q(0), a, b, Q(1)):
            def theta(s):
                return z**len(s)*(mark if 3 in s else 1)

            direct = [Q(0), Q(0)]
            deleted = [Q(0), Q(0)]
            for weight, parts in data:
                root = next(s for s in parts if 0 in s)
                other = weight*prod(1+c*theta(s) for s in parts if 0 not in s)
                direct[0] += other
                direct[1] += other*theta(root)
            for f, _ in subsets(rest, Q(1, 2)):
                parts = components(vertices-{0}, f)
                factors = [((1+w)**len(s & neighbors), theta(s)) for s in parts]
                deleted[0] += w**len(f)*prod(h+c*t for h, t in factors)
                deleted[1] += z*w**len(f)*prod(1+(c+h-1)*t for h, t in factors)
            assert direct == deleted
            count += 1
        pins = {}
        for flags in product((0, 1), repeat=3):
            p = frozenset([0] + [i+1 for i, flag in enumerate(flags) if flag])
            pins[p] = sum(weight*(1+c)**sum(s.isdisjoint(p) for s in parts)
                          for weight, parts in data)
            assert pins[p] >= 0
        for p, value in pins.items():
            for v in vertices-p:
                larger = pins[p | {v}]
                assert larger >= value
                if any(set(e) & p and v in e for e in edges) and (x or len(edges) >= 4):
                    assert larger*w*(x or 1) <= value*(1+w)
        mixed = sum(val*z**(4-len(p))*(1-z)**(len(p)-1) for p, val in pins.items())
        assert mixed == sum(weight*prod(1+c*z**len(s) for s in parts if 0 not in s)
                            for weight, parts in data)
    print(count, "signed root deletions and", count//4, "pin comparisons and mixtures")


def coefficient_checks():
    """Section 3. Check coarsening against differences on contracted paths."""
    # Three labelled leaves of a tree with a two-edge arm at label 1.
    edges = [(1, 4), (4, 0), (0, 2), (0, 3)]
    vertices, labels = set(range(5)), {1, 2, 3}
    w, z, c = Q(5), Q(4, 5), Q(-3)
    terms = [(set(f), w**len(f), components(vertices, f))
             for f, _ in subsets(edges, Q(1, 2))]
    count = 0
    for active, _ in subsets(sorted(labels), Q(1, 2)):
        pinned = labels-set(active)
        if not active:
            continue
        partitions = {}
        for _, weight, parts in terms:
            if any(s.intersection(active) and s & pinned for s in parts):
                continue
            pi = frozenset(frozenset(s & labels) for s in parts if s.intersection(active))
            value = weight*prod(z**len(s) if s & labels else 1+c*z**len(s)
                                for s in parts if not (s & pinned))
            partitions[pi] = partitions.get(pi, 0)+value
        for pi in partitions:
            forced = set()
            for block in pi:
                if len(block) > 1:
                    forced.update(e for e in edges if set(e) & block)
                    if 1 in block:
                        forced.add((4, 0))
            lhs = Q(0)
            for on, _ in subsets(active, Q(1, 2)):
                # Forced edges already paid for. Their endpoints act as one vertex.
                val = sum(weight*prod(1+c*z**len(s) for s in parts if (s & labels) <= set(on))
                          for f, weight, parts in terms if forced <= f)
                lhs += (-1)**(len(active)-len(on))*val
            rhs = sum(c**len(tau)*value for tau, value in partitions.items()
                      if all(any(block <= group for group in tau) for block in pi))
            assert lhs == rhs
            count += 1
    print(count, "terminal partition identities")


def activity_checks():
    """Test both changes of order on every tree of a square with a diagonal."""
    edges = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    count = 0
    for tree in combinations(edges, 3):
        if len(components(range(4), tree)) != 1:
            continue
        outside = set(edges)-set(tree)
        cuts = {}
        for edge in tree:
            side = components(range(4), set(tree)-{edge})[0]
            cuts[edge] = {f for f in outside if len(side.intersection(f)) == 1}
        paths = {f: {e for e in tree if f in cuts[e]} for f in outside}

        def activities(order):
            def active(e, rivals):
                return all(order.index(e) < order.index(f) for f in rivals)
            return ({e for e in tree if active(e, cuts[e])},
                    {f for f in outside if active(f, paths[f])})

        hits = {min(path) for path in paths.values()}
        reps = {min(cuts[e]) for e in hits}
        for order in permutations(edges):
            old, _ = activities(order)
            internal, external = activities(sorted(order, key=lambda e: (e not in reps, e not in hits)))
            assert internal <= old and external <= reps
            internal, external = activities(sorted(order, key=lambda e: e not in hits))
            assert internal <= old | hits and not external
            count += 1
    print(count, "tree and order pairs for both activity comparisons")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    finite_checks()
    scalar_checks()
    signed_checks()
    coefficient_checks()
    activity_checks()
