"""Exact integer checks in TWELVE.md. Run with Python 3, assertions enabled."""

from collections import Counter
from itertools import product
from math import gcd, isqrt


def singles(u, total):
    """Lower bound for supports meeting a u-set with y-sum total just once."""
    n = 12 * (67*u - 8*u*u - 48) + (2*total + u - 24)**2
    return max(0, (n + 47)//48, 14*u - total - 3*u*(u-1))


def lower(u, f=0):
    """Budget for a union of classes with f named sites in no outward triple."""
    def cost(y):
        extra = sum(max(0, 14 - v - 3*(u-1)) for v in y[:f])
        return sum(v*(v-1) for v in y) + 3*singles(u, sum(y)) + 5*extra
    return min(cost(y) for y in product(range(11), repeat=u))


def signed_vectors():
    for u in range(5):
        for c in ((2, 3) if u == 1 else (2,)):
            for i, j in product(range(13-u), range(u+1)):
                z = (1,)*i + (-1,)*(12-u-i) + (c,)*j + (-c,)*(u-j)
                if sum(z) > 0 or (sum(z) == 0 and 2*i >= 12-u):
                    yield z


def known_cost(z, q):
    """Minimum excess budget per unit of squared (Bz)/q, rounded down."""
    groups = Counter(z)
    minimum = None
    for p in product(*(range(n+1) for n in groups.values())):
        b = sum(p)
        r, rem = divmod(sum(k*d for k, d in zip(groups, p)), q)
        if b < 2 or b > 10 or rem or not r:
            continue
        h = sum(d for k, d in zip(groups, p) if abs(k) > 1)
        cost = (b*(b-2) - 3*(h == 1)) // (r*r)
        minimum = cost if minimum is None else min(minimum, cost)
    return minimum


def profiles(z, a, q, k):
    """One row of E=2qD-qJ, with z-entry k. Here sum(z)=0."""
    j = z.index(k)
    target = 11*q*q
    m = isqrt(target)
    states = {(0, 0, 0, 0)}
    for i, v in enumerate(z):
        residue = 2*a*k*v - q*(i != j)
        entries = range(-m + (residue + m) % (2*q), m+1, 2*q)
        states = {(norm+x*x, s+x, r+v*x, x if i == j else d)
                  for norm, s, r, d in states for x in entries if norm+x*x <= target}
    result = set()
    for norm, s, r, d in states:
        if norm != target:
            continue
        y, rem = divmod(s + 11*q, 2*q)
        v, rem2 = divmod(r, q)
        assert not rem and not rem2
        if 0 <= y <= 10:
            result.add((y, v, d))
    return result


def check_energy(z, q, rows, cost):
    """Minimum degree budget by trace residue, energy and exceptional degree sum."""
    u = sum(abs(k) > 1 for k in z)
    states = {(0, 0, 0): 0}
    for k in z:
        new = {}
        for (tr, norm, total), spent in states.items():
            for y, v, d in rows[k]:
                val = spent + y*(y-1)
                if val > 96:
                    continue
                key = ((tr+d) % (14*q), norm+v*v, total+y*(abs(k) > 1))
                new[key] = min(val, new.get(key, 97))
        states = new
    for (tr, norm, total), spent in states.items():
        h, rem = divmod(49*sum(k*k for k in z) - norm, 4*q*q)
        if not tr and h > 0 and not rem:
            assert spent + 3*singles(u, total) + cost*h > 96, (z, q, h)


def check():
    assert [lower(u) for u in (2, 3, 4)] == [58, 72, 78]
    assert [lower(u, 1) for u in (2, 3)] == [97, 98]
    assert lower(4, 2) == 103
    counts = Counter()
    for z in signed_vectors():
        length = sum(k*k for k in z)
        s = sum(z)
        for q in range(2, length+1):
            c = max(map(abs, z))
            if length % q or s % q or (c > 1 and q <= c+1):
                continue
            for a in range(1, q):
                kappa = a*length//q
                if gcd(a, q) > 1 or (q % 2 == 0 and kappa % 2 == 0):
                    continue
                if s:
                    assert 49*length + 8*s*s < 58*q*s - 12*q*q
                    counts["unbalanced"] += 1
                    continue
                rows = {k: profiles(z, a, q, k) for k in set(z)}
                if (kappa-7) % q == 0 and all(
                        any(v == 7*k for y, v, d in opts) for k, opts in rows.items()):
                    assert kappa == 7, (z, a, q)
                    counts["switch"] += 1
                cost = known_cost(z, q)
                if cost is None:
                    continue
                if c == 1 and q % 2 == 0:
                    for r in range(q):
                        restricted = {k: [p for p in opts if (p[1]-(2*r+1)*k) % (2*q) == 0]
                                      for k, opts in rows.items()}
                        if all(restricted.values()):
                            check_energy(z, q, restricted, cost)
                            counts["energy"] += 1
                else:
                    check_energy(z, q, rows, cost)
                    counts["energy"] += 1
    print(dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    check()
