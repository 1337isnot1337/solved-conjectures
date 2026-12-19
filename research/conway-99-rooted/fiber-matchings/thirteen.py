"""Finite support and modular-lift checks for THIRTEEN.md. Python 3.10+."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def passes(z, q):
    """Try each multiple and subtract q from any number of largest residues."""
    for h in range(1, q//2+1):
        w = sorted((h*v % q for v in z), reverse=True)
        length, s = sum(v*v for v in w), sum(w)
        for v in w + [0]:
            if 49*length + 8*s*s + 13*q*q < 58*q*abs(s):
                return False
            length += q*q - 2*q*v
            s -= q
    return True


@cache
def primes(n):
    """Prime divisors greater than five."""
    assert n > 0
    result = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            if p > 5:
                result.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 5:
        result.append(n)
    return result


@cache
def cut(v, pairs, triples):
    """Necessary budget for v sites above a threshold in absolute residue."""
    for y in range(14*v+1):
        k, r = divmod(y, v)
        numerator = 13*(67*v - 8*v*v - 52) + (2*y + v - 26)**2
        s = max(0, (numerator+51)//52, 14*v-y-3*v*(v-1))
        charge = k*((k-1)*v+2*r) + 3*s + {6: 21, 7: 48}.get(v, 0)
        charge += 5*max(0, s-3*pairs) + 7*max(0, s-3*pairs-triples)
        if charge <= 130:
            return True
    return False


def magnitudes(u, w=(1,)*6):
    v = u-len(w)
    if not v:
        yield w
        return
    yield from magnitudes(u, w+(w[-1],))
    for m in range(w[-1]+1, sum(w[-3:])+1):
        pairs = sum(a+b >= m for a, b in combinations(w, 2))
        triples = sum(a+b+c >= m for a, b, c in combinations(w, 3))
        if not cut(v, pairs, triples):
            break
        yield from magnitudes(u, w+(m,))


def large_class():
    count = Counter()
    for u in range(8, 14):
        for w in magnitudes(u):
            groups = Counter(w)
            for p in primes(sum(x*x for x in w)):
                if p <= 2*w[-1]:
                    continue
                for pos in product(*(range(m+1) for m in groups.values())):
                    s = sum(k*(2*i-m) for i, (k, m) in zip(pos, groups.items()))
                    if s % p or s < 0 or (s == 0 and 2*pos[0] < groups[1]):
                        continue
                    z = [x for i, (k, m) in zip(pos, groups.items()) for x in [k]*i+[-k]*(m-i)]
                    assert not passes(z, p), (p, z)
                    count[u] += 1
    print("Large-class lift tests by weight", dict(count))


@cache
def matching(sizes, loop=True):
    if not sizes:
        return 0
    a, tail = sizes[-1], sizes[:-1]
    best = matching(tail, loop)
    if loop:
        best = max(best, a*(a-1)//2 + matching(tail, False))
    for i, b in enumerate(tail):
        best = max(best, min(a, 3)*b + matching(tail[:i]+tail[i+1:], loop))
    return best


def deficit(classes):
    sizes = [m for pair in classes for m in pair if m]
    loss = 0
    for a, b in classes:
        for v, opposite in ((a, b), (b, a)):
            if not v:
                continue
            other = sizes.copy()
            other.remove(v)
            if opposite:
                other.remove(opposite)
            if v > 1:
                other.append(v-1)
            loss += v*max(0, 13-3*opposite-matching(tuple(sorted(other))))
    return loss


def partitions(n, top=5):
    if n == 0:
        yield ()
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,)+rest


def patterns(u):
    for parts in partitions(u):
        for signs in product(*(range(k//2+1) for k in parts)):
            if any(a == b and x > y for a, b, x, y in zip(parts, parts[1:], signs, signs[1:])):
                continue
            classes = tuple((k-i, i) for k, i in zip(parts, signs))
            cap = 3*sum(x*y for x, y in classes)
            if cap < (29 if u == 12 else 20):
                continue
            if u == 13 and deficit(classes) > 2*cap-39:
                continue
            assert sum(parts[:2]) >= 7
            yield classes


def neg(w):
    return -w[0], -w[1]


def label(w):
    return max(w, neg(w))


def symbols():
    """Each pair (x,y) stands for x+h*y modulo an unknown prime."""
    frontier = set()
    for u in (12, 13):
        for a, b, *free in patterns(u):
            start = ((1, 0),)*a[0]+((-1, 0),)*a[1]+((0, 1),)*b[0]+((0, -1),)*b[1]
            frontier.add((start, tuple(sorted(free))))
    while frontier:
        new = set()
        for z, free in frontier:
            if not free:
                yield z
                continue
            v = sum(a+b for a, b in free)
            used = set(map(label, z))
            for size in ((2, 3) if v == 1 else (2,)):
                values = {(-sum(x), -sum(y)) for x, y in
                          (zip(*r) for r in combinations(z, size))}
                for w in values:
                    if w == (0, 0) or label(w) in used:
                        continue
                    for a, b in set(free):
                        rest = list(free)
                        rest.remove((a, b))
                        for x, y in (((a, b), (b, a)) if b and a != b else ((a, b),)):
                            new.add((tuple(sorted(z+(w,)*x+(neg(w),)*y)), tuple(rest)))
        frontier = new


def parameters(z):
    a = sum(x*x for x, y in z)
    b = sum(x*y for x, y in z)
    c = sum(y*y for x, y in z)
    total = sum(x for x, y in z), sum(y for x, y in z)
    if any(total):
        flags = {total}
    else:
        sums = {(0, 0)}
        for x, y in z:
            sums |= {(i+x, j+y) for i, j in sums}
        flags = {label(r) for r in sums if any(r)} | {(a, b)}
    for d, e in flags:
        for p in primes(a*e*e - 2*b*d*e + c*d*d):
            if e % p:
                yield p, -d*pow(e, -1, p) % p
            elif not d % p:
                for h in range(2, p-1):
                    if not (a+2*b*h+c*h*h) % p:
                        yield p, h


def small_classes():
    count = 0
    seen = set()
    for z in symbols():
        count += 1
        classes = len(set(map(label, z)))
        for p, h in parameters(z):
            w = tuple(sorted((x+h*y) % p for x, y in z))
            if 0 in w or len({min(v, p-v) for v in w}) != classes or (p, w) in seen:
                continue
            seen.add((p, w))
            assert not passes(w, p), (p, w)
    print("Symbolic patterns, distinct tests and largest tested prime",
          count, len(seen), max(p for p, w in seen))


def orbit(z, q):
    return min(tuple(sorted(h*v % q for v in z))
               for h in range(1, q) if gcd(h, q) == 1)


def lifts(z, q, p):
    choices = (combinations_with_replacement(range(p), n) for n in Counter(z).values())
    for parts in product(*choices):
        w = tuple(v+q*m for v, m in zip(z, (a for part in parts for a in part)))
        if q == 1 and w.count(0) > 5:
            continue
        if sum(w) % (p*q) or sum(v*v for v in w) % (p*q):
            continue
        if passes(w, p*q):
            yield orbit(w, p*q)


def small_powers():
    words = {}
    for p in (2, 3, 5):
        tier, q = {(0,)*13}, 1
        while tier:
            tier = {w for z in tier for w in lifts(z, q, p)}
            q *= p
            if tier:
                words[q] = tier
                print(q, sorted("".join(map(str, z)) for z in tier))
    assert set(words) == {2, 3, 4, 5, 8, 9}
    return words


def align(z, w):
    """Permute w, sorting within each set of equal entries of z."""
    left = Counter(w)

    def visit(prefix):
        i = len(prefix)
        if i == len(z):
            yield prefix
            return
        for a in left:
            if left[a] and (i == 0 or z[i-1] != z[i] or prefix[-1] <= a):
                left[a] -= 1
                yield from visit(prefix+(a,))
                left[a] += 1

    yield from visit(())


def mixed(words):
    for q, d in [(5, 3), (5, 2), (3, 2)]:
        sizes = set()
        for z, w in product(words[q], words[d]):
            for v in align(z, w):
                if passes([i*d+j*q for i, j in zip(z, v)], q*d):
                    assert all(i or not j for i, j in zip(z, v))
                    sizes.add(13-v.count(0))
        print("Mixed orders and second weights", q, d, sorted(sizes))


def binary(words):
    def valid(v, q):
        g = gcd(q, *v)
        return g == q or orbit([i//g for i in v], q//g) in words[q//g]

    for q, d in [(4, 4), (8, 2), (8, 4)]:
        tested = 0
        for z, w in product(words[q], words[d]):
            if sum(i % 2 for i in z) != 8 or sum(i % 2 for i in w) != 8:
                continue
            for v in align(z, w):
                if any(i == j == 0 for i, j in zip(z, v)):
                    continue
                if sum((i+j) % 2 for i, j in zip(z, v)) != 8:
                    continue
                tested += 1
                for a, b in product(range(1, q), range(1, d)):
                    r = [(a*i+b*j*(q//d)) % q for i, j in zip(z, v)]
                    if not valid(r, q):
                        break
                else:
                    raise AssertionError((q, d, z, v))
        print("Binary orders and full-support tests", q, d, tested)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert not any(cut(v, 0, 0) for v in range(1, 8))
    assert not any(cut(v, 0, 1000) for v in range(2, 7))
    large_class()
    small_classes()
    words = small_powers()
    mixed(words)
    binary(words)
