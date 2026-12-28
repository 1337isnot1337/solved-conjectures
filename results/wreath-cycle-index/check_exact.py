"""Exact checks of Theorems 1 and 2. Standard library only.

For partial orders on two to four labelled points and small factors, the script lists all
elements of the generalised wreath product and computes its cycle index and its numbers of
orbits on tuples directly. It compares them with the sums over order-preserving maps into
partition lattices. Where the whole cycle index is compared, all tuples up to the degree of
the group are used.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import comb, factorial, prod


def need(cond, what):
    if not cond:
        raise SystemExit("FAILED: " + what)


# ---------- permutation groups and direct computation ----------
def closure(gens, n):
    one = tuple(range(n)); seen, todo = {one}, [one]
    while todo:
        g = todo.pop()
        for s in gens:
            h = tuple(s[a] for a in g)
            if h not in seen: seen.add(h); todo.append(h)
    return sorted(seen)


def cycle_type(g):
    """Sorted tuple of cycle lengths."""
    seen, out = set(), []
    for x in range(len(g)):
        if x not in seen:
            y, k = x, 0
            while y not in seen: seen.add(y); y = g[y]; k += 1
            out.append(k)
    return tuple(sorted(out))


def cycle_index(group):
    """Dictionary: cycle type -> proportion of elements."""
    count, size = Counter(), 0
    for g in group: count[cycle_type(g)] += 1; size += 1
    return {t: Fraction(c, size) for t, c in count.items()}, size


def moment(Z, tau):
    """M_tau from a cycle index, tau given by its cycle type (Lemma 1, first formula)."""
    m, total = Counter(tau), Fraction(0)
    for t, w in Z.items():
        c = Counter(t)
        total += w * prod(k ** e * prod(c[k] - a for a in range(e)) for k, e in m.items())
    return total


def rebuild(M, degree):
    """Cycle index from the numbers M_tau (Lemma 1, second formula)."""
    Z = Counter()
    for tau, value in M.items():
        m = Counter(tau); terms = {(): value / prod(k ** e * factorial(e) for k, e in m.items())}
        for k, e in m.items():                      # multiply by (s_k - 1)^e
            new = Counter()
            for t, v in terms.items():
                for a in range(e + 1):
                    new[tuple(sorted(t + (k,) * a))] += v * (-1) ** (e - a) * comb(e, a)
            terms = new
        for t, v in terms.items(): Z[t] += v
    return {t: v for t, v in Z.items() if v}


# ---------- partial orders and generalised wreath products ----------
def posets(n):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for bits in product((0, 1), repeat=len(pairs)):
        r = {p for p, b in zip(pairs, bits) if b}
        if any((j, i) in r for i, j in r): continue
        if all((i, l) in r for i, j in r for k, l in r if j == k): yield r      # (i, j) in r: i < j


def order(factors, r):
    n = len(factors)
    return prod(len(factors[i]) ** prod(len(factors[j][0]) for j in range(n) if (i, j) in r) for i in range(n))


def wreath(factors, r):
    n = len(factors); deg = [len(G[0]) for G in factors]
    X = list(product(*map(range, deg))); index = {x: a for a, x in enumerate(X)}
    up = [[j for j in range(n) if (i, j) in r] for i in range(n)]
    dom = [list(product(*(range(deg[j]) for j in up[i]))) for i in range(n)]
    where = [[dom[i].index(tuple(x[j] for j in up[i])) for x in X] for i in range(n)]
    for f in product(*(product(factors[i], repeat=len(dom[i])) for i in range(n))):
        yield tuple(index[tuple(f[i][where[i][a]][x[i]] for i in range(n))] for a, x in enumerate(X))


# ---------- the sums over order-preserving maps ----------
def partitions_of(items, most):
    """Partitions of a tuple into at most `most` blocks, as tuples of frozensets."""
    def go(k, blocks):
        if k == len(items): yield tuple(frozenset(b) for b in blocks); return
        for a in range(len(blocks)): yield from go(k + 1, blocks[:a] + [blocks[a] + [items[k]]] + blocks[a + 1:])
        if len(blocks) < most: yield from go(k + 1, blocks + [[items[k]]])
    yield from go(0, [])


def meet(parts, N):
    label = {a: tuple(next(k for k, b in enumerate(p) if a in b) for p in parts) for a in N}
    blocks = {}
    for a in N: blocks.setdefault(label[a], []).append(a)
    return tuple(sorted((frozenset(b) for b in blocks.values()), key=min))


def type_on(perm, points):
    """Cycle type of the map perm (a dictionary) on a set of hashable points."""
    seen, out = set(), []
    for x in points:
        if x not in seen:
            y, k = x, 0
            while y not in seen: seen.add(y); y = perm[y]; k += 1
            out.append(k)
    return tuple(sorted(out))


def theorem_sum(factors, Zs, r, tau_type, injective=True):
    """Right side of Theorem 2, or of Theorem 1 if tau is the identity."""
    N = tuple(range(sum(tau_type))); tau, a = {}, 0
    for k in tau_type:
        for b in range(k): tau[a + b] = a + (b + 1) % k
        a += k
    power = lambda S, e: S if e == 0 else power(frozenset(tau[x] for x in S), e - 1)
    n = len(factors); deg = [len(G[0]) for G in factors]
    todo = sorted(range(n), key=lambda i: sum((i, j) in r for j in range(n)))   # larger elements first
    M = lru_cache(None)(lambda i, t: moment(Zs[i], t))

    @lru_cache(None)
    def refinements(i, plus):
        """All tau-invariant partitions below `plus` with nonzero weight, and their weights."""
        out, left = [((), Fraction(1))], set(plus)
        while left:
            B = min(left, key=min); O = [B]
            while power(O[-1], 1) != B: O.append(power(O[-1], 1))
            left -= set(O); q = len(O); choices = []
            for p in partitions_of(tuple(sorted(B)), deg[i]):
                back = {b: power(b, q) for b in p}
                if set(back.values()) == set(p):
                    w = M(i, type_on(back, p))
                    if w: choices.append((tuple(power(b, e) for e in range(q) for b in p), w))
            out = [(P + p, v * w) for P, v in out for p, w in choices]
        return out

    @lru_cache(None)
    def label(p):
        where = {a: k for k, b in enumerate(p) for a in b}
        return tuple(where[a] for a in N)

    def go(pos, pi):
        if pos == n:
            return Fraction(1)
        i = todo[pos]; plus = meet([pi[j] for j in range(n) if (i, j) in r], N) if N else ()
        if pos == n - 1 and injective:                     # last level: keep the sum over p with meet 0
            before = tuple(zip(*(label(p) for p in pi.values()))) if pi else ((),) * len(N)
            return last(i, plus, normal(before))
        return sum((w * go(pos + 1, {**pi, i: p}) for p, w in refinements(i, plus)), Fraction(0))

    def normal(keys):
        """Names 0, 1, ... for equal entries, in order of appearance."""
        names = {}
        return tuple(names.setdefault(k, len(names)) for k in keys)

    @lru_cache(None)
    def last(i, plus, before):
        return sum((w for p, w in refinements(i, plus) if len(set(zip(before, label(p)))) == len(N)), Fraction(0))
    return go(0, {})


def types(n, largest=None):
    largest = largest or n
    if n == 0: yield (); return
    for k in range(min(n, largest), 0, -1):
        for t in types(n - k, k): yield tuple(sorted(t + (k,)))


def up_to_isomorphism(orders, n):
    seen, out = set(), []
    for r in orders:
        key = min(tuple(sorted((p[i], p[j]) for i, j in r)) for p in permutations(range(n)))
        if key not in seen: seen.add(key); out.append(r)
    return out


C2 = closure([(1, 0)], 2); C3 = closure([(1, 2, 0)], 3); S3 = closure([(1, 0, 2), (1, 2, 0)], 3)
C4 = closure([(1, 2, 3, 0)], 4); F2 = closure([(1, 0, 2)], 3)                   # F2 has a fixed point
P = {n: list(posets(n)) for n in (2, 3)}
need([len(P[n]) for n in (2, 3)] == [3, 19], "number of partial orders")
NN = {(0, 2), (1, 2), (1, 3)}                                                    # a < c, b < c, b < d


def compare(name, factors, orders, top, limit=40000):
    """Compare all M_tau with |N| <= top. If top is the degree, compare the whole cycle index."""
    Zs = [cycle_index(G)[0] for G in factors]; degree = prod(len(G[0]) for G in factors); top = min(top, degree)
    done = 0
    for r in orders:
        if order(factors, r) > limit: continue
        Z, size = cycle_index(wreath(factors, r)); need(size == order(factors, r), "order of the group")
        M = {t: theorem_sum(factors, Zs, r, t) for n in range(top + 1) for t in types(n)}
        for t, v in M.items(): need(v == moment(Z, t), f"Theorem 2 for {name}, {sorted(r)}, tau of type {t}")
        if top == degree: need(rebuild(M, degree) == Z, f"cycle index for {name}, {sorted(r)}")
        for n in range(1, 4):                                                    # orbits on all n-tuples
            fixed = sum(w * t.count(1) ** n for t, w in Z.items())
            need(theorem_sum(factors, Zs, r, (1,) * n, injective=False) == fixed, f"Theorem 1 for {name}, {sorted(r)}, n={n}")
        done += 1
    need(done > 0, "some partial order was checked")
    print(f"{name}: {done} of {len(orders)} partial orders, all tau on at most {top} points"
          + (", whole cycle index" if top == degree else f" (degree {degree})"), flush=True)


compare("C2, C2", [C2, C2], P[2], 4)
compare("S3, C2", [S3, C2], P[2], 6)
compare("C2 with a fixed point, C2", [F2, C2], P[2], 6)
compare("C4, C2", [C4, C2], P[2], 8)
five = up_to_isomorphism(P[3], 3); need(len(five) == 5, "partial orders up to isomorphism")
compare("C2, C2, C2", [C2, C2, C2], five, 8)
compare("C2, C3, C2", [C2, C3, C2], P[3], 3)
compare("N with C2, C2, C2, C2", [C2] * 4, [NN], 6)
compare("N with C2, C3, C2, C2", [C2, C3, C2, C2], [NN], 5)
print("all checks passed")
