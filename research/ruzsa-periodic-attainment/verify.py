"""Check explicit witnesses and exact small cyclic maxima for x+y=kz.

Python 3.10 or later. Run with assertions enabled. No external packages.
Each tuple of radices starts at the least significant digit. In an occupied
digit dictionary a None child allows every remaining digit independently.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from math import gcd, prod


def primes(n):
    p = 2
    while p * p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def v2(n):
    return (n & -n).bit_length() - 1


def formula(k):
    """Return a branch name and the claimed optimum as a fraction."""
    if k == 2:
        return "invariant", Fraction(0)
    if k % 2:
        return "odd", Fraction(1, 2)
    p = next((p for p in primes(k) if p % 4 == 3), None)
    if p:
        return "3 mod 4", Fraction(1, 2) - Fraction(p - 1, 2*k*p)
    if k == 4:
        return "four", Fraction(2, 5)
    h = k // 2
    if h % 2:
        r, q = min((v2(p-1), p) for p in primes(h))
        f = Fraction(1, 2)
        depth = []
        for _ in range(r):
            depth.append(f)
            f = (1-f)/2
        density = (q - depth[-1]*(q-1))/(2*q)
        for f in reversed(depth):
            density = (f*(h-1) + density)/h
        return "odd half", density
    u = k // 4
    q = next((p for p in primes(u) if p % 8 == 5), None)
    tau = Fraction(3, 4)
    if q:
        case = "5 mod 8"
        tau += Fraction(1, 4*q)
    elif u % 2 == 0:
        case = "even quarter"
    else:
        w = next((p for p in primes(u) if p % 16 == 9), u)
        case = "odd quarter"
        tau += Fraction(5*w + 3, 16*w*k)
    return case, Fraction(k-1, 2*k) - (1-tau)/(k*k)


def interval(n, start, size):
    return {(start+i) % n for i in range(size)}


def lifts(n, d, residues):
    return {i for i in range(n) if i % d in residues}


def twice_odd(h):
    r, q = min((v2(p-1), p) for p in primes(h))
    quotient = h // q

    def length(n, i):
        a = (n-1)//2
        for _ in range(i):
            assert a % 2 == 0
            a = (n-1-a)//2
        return a

    size = (q-length(q, r-1))//2
    a = {((-2)**r * (pow(2, -1, q) + x)) % q: None for x in range(size)}
    for i in reversed(range(r)):
        digits = lifts(h, q, range(1, length(q, i)+1))
        digits.update(x*q for x in range(1, length(quotient, i)+1))
        full = {x*(-2)**i % h: None for x in digits}
        assert 0 not in full
        a = {**full, 0: a}
    return (h,)*r + (q,), a


def four_times(u, case):
    k = 4*u
    a, b = 2*u, 3*u
    if case == "5 mod 8":
        a, b = 0, u
        q = next(p for p in primes(u) if p % 8 == 5)
        v, g, c = u//q, (q-1)//4, (q-1)//2
        p = lifts(k, q, range(1, g+1)) | {q*i for i in range(v+1)}
        e = lifts(k, q, range(c+1, c+g+1)) | {c+q*i for i in range(v)}
        s = (3*q+1)//8
        x = dict.fromkeys(lifts(k, q, interval(q, (g+1)*pow(2, -1, q), s)))
        y = dict.fromkeys(lifts(k, q, interval(q, (c+g+1)*pow(2, -1, q), s)))
    elif case == "even quarter":
        p, e = set(range(a, b+1)), set(range(u))
        x = dict.fromkeys(interval(k, b//2, b//2))
        y = dict.fromkeys(interval(k, u//2, b//2))
    else:
        w = next((p for p in primes(u) if p % 16 == 9), u)
        n, v, c = (w-1)//8, u//w, (w-1)//2
        p = lifts(k, w, range(1, 2*n+1)) | {w*i for i in range(2*v, 3*v+1)}
        e = lifts(k, w, range(c+1, c+2*n+1)) | {c+w*i for i in range(v)}
        s, t = (3*u-1)//2, (c+u-1)//2
        x = dict.fromkeys(lifts(k, w, interval(w, s-3*n, 3*n)))
        x.update(dict.fromkeys((s+w*i) % k for i in range((3*v+1)//2)))
        y = dict.fromkeys(lifts(k, w, interval(w, t-3*n, 3*n)))
        if n % 2:
            y.update(dict.fromkeys((t+w*i) % k for i in range((3*v+1)//2)))
            z = interval(w, (t+1)*pow(2, -1, w), (5*n+1)//2)
            x[s] = dict.fromkeys(lifts(k, w, z))
        else:
            assert v == 1
            t += u
            y.update(dict.fromkeys([t % k, (t+2*u) % k]))
            z = (t+u)//2
            x[s] = dict.fromkeys(lifts(k, u, interval(u, z+1, 5*n//2)))
            x[s].update(dict.fromkeys(lifts(k, 2*u, {z})))
    assert {a, b} <= p
    regular = dict.fromkeys(p)
    regular[a] = x
    regular[b] = y
    # Use the actual sumset to define the unoccupied non-self classes.
    forbidden = {(i+j) % k for i in p for j in p}
    assert len(forbidden) == 2*u+1
    digits = dict.fromkeys(set(range(k)) - forbidden)
    digits.update({0: regular, 2*u: dict.fromkeys(e)})
    return (k,) * (4 if case == "odd quarter" else 3), digits


def witness(k, case):
    if case == "invariant":
        return (2,), {}
    if case == "odd":
        return (2,), {1: None}
    if case == "four":
        return (5,), {2: None, 3: None}
    if case == "3 mod 4":
        p = next(p for p in primes(k) if p % 4 == 3)
        digits = {}
        for i in range(1, k//2):
            digits[i if i % p <= p//2 else k-i] = None
        for shift in (0, 1):
            start = ((p+1)//2 - shift)*pow(2, -1, p)
            digits[shift*k//2] = dict.fromkeys(interval(p, start, (p+1)//4))
        return (k, p), digits
    if case == "odd half":
        return twice_odd(k//2)
    return four_times(k//4, case)

def cardinality(radices, node):
    if node is None:
        return prod(radices)
    assert all(0 <= i < radices[0] for i in node)
    if not node:
        return 0
    sizes = [cardinality(radices[1:], child) for child in node.values()]
    assert min(sizes) > 0
    return sum(sizes)


def solution(k, radices, left, right, target, carry):
    """Decide a+b-kc+carry=0 modulo the remaining product, low digit first."""
    if not radices:
        return True
    if left == {} or right == {} or target == {}:
        return False
    if left is None or right is None:
        return True  # A free summand absorbs the remaining carry.
    r = radices[0]
    if target is None:
        g = gcd(k, prod(radices))
        # The chosen factorizations make this projection a single digit.
        assert r % g == 0
        residues = {i % g for i in right}
        return any((-i-carry) % g in residues for i in left)
    for c, subtarget in target.items():
        for a, subleft in left.items():
            b = (k*c - a - carry) % r
            if b not in right:
                continue
            higher = (a+b-k*c+carry)//r
            if solution(k, radices[1:], subleft, right[b], subtarget, higher):
                return True
    return False


def selected(n, radices, node):
    for base in radices:
        if node is None:
            return True
        n, digit = divmod(n, base)
        if digit not in node:
            return False
        node = node[digit]
    return True


def direct_test(k, radices, node, size):
    """Expand small periods completely and rotate a bit mask for each sum."""
    m = prod(radices)
    points = [i for i in range(m) if selected(i, radices, node)]
    assert len(points) == size
    mask = sum(1 << x for x in points)
    targets = sum(1 << x for x in {k*a % m for a in points})
    for a in points:
        assert not ((mask << a | mask >> (m-a)) & targets)


@cache
def optimum(m, residue):
    """Exact finite maximum by branching on forbidden sets of size 1, 2 or 3."""
    edges = {(1 << x) | (1 << y) | (1 << ((residue*y-x) % m))
             for x in range(m) for y in range(m)}
    edges = sorted(edges, key=int.bit_count)
    best = 0

    def search(kept, choices, constraints):
        nonlocal best
        remaining = [e for e in constraints if not e & ~(kept | choices)]
        if not remaining:
            best = max(best, (kept | choices).bit_count())
            return
        if (kept | choices).bit_count() <= best:
            return
        edge = min(remaining, key=lambda e: (e & choices).bit_count())
        free = edge & choices
        while free:
            bit = free & -free
            choices ^= bit
            search(kept, choices, remaining)
            kept |= bit
            free ^= bit

    search(0, (1 << m)-1, edges)
    return best


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    # Include odd quarters with a genuine factor split, high prime powers,
    # and twice-odd coefficients with several successive digits.
    cases = sorted(set(range(1, 261)) | {290, 328, 340, 388, 514, 578, 656, 1156,
                                         2*17*41, 4*17*41})
    counts = Counter()
    expanded = 0
    comparisons = 0
    for k in cases:
        name, value = formula(k)
        radices, digits = witness(k, name)
        size = cardinality(radices, digits)
        assert Fraction(size, prod(radices)) == value, (k, value, size, radices)
        assert not solution(k, radices, digits, digits, digits, 0), k
        counts[name] += 1
        if prod(radices) <= 20000:
            direct_test(k, radices, digits, size)
            expanded += 1
        for modulus in range(2, 23):
            best = optimum(modulus, k % modulus)
            assert Fraction(best, modulus) <= value, (k, modulus, best)
            comparisons += 1
        if k in (4, 6, 8, 10, 20, 50, 68, 82, 164, 514, 4*17*41):
            print(k, name, value, "period", prod(radices))
    print("Witnesses", len(cases), dict(sorted(counts.items())))
    print("Fully expanded", expanded)
    print("Small-modulus comparisons", comparisons, "distinct searches", optimum.cache_info().misses)


if __name__ == "__main__":
    main()
