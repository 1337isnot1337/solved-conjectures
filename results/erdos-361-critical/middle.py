"""Aperiodic threefold sums at the first three middle crossings."""

from itertools import combinations_with_replacement
from math import ceil, gcd
from fractions import Fraction as F

from linear import exclude, lin


def failures(d, m, multiple=420):
    """Return all pairs up to unit scaling. The affine search also moves zero."""
    units = [i for i in range(1, d) if gcd(i, d) == 1]
    primes = [i for i in range(2, d+1)
              if d % i == 0 and all(i % j for j in range(2, i))]
    assert len(primes) <= 2
    periods = [d//p for p in primes]
    found = set()

    def check(a, t):
        triple = {sum(c) % d for c in combinations_with_replacement(a, 3)}
        assert t not in triple
        if any(all((i+j) % d in triple for i in triple) for j in periods):
            return
        for z in a:
            r = (t-3*z) % d
            if r % gcd(d, multiple):
                continue
            candidates = [(tuple(sorted((i-z)*u % d for i in a)), r*u % d)
                          for u in units]
            found.add(min(candidates, key=lambda p: (p[0][::-1], p[1])))

    # Normalize an ordered pair of unit difference to 0 and 1, minimizing
    # the transformed target. Reversing the pair takes t to d+3-t.
    mask = (1 << d)-1
    for t in range(4, (d+3)//2+1):
        ban = [0]*d
        possible = mask
        for i in range(d):
            if 3*i % d == t:
                possible ^= 1 << i
            for j in range(d):
                if (i+2*j) % d == t:
                    ban[i] |= 1 << j
            for u in units:
                if (t-3*i)*pow(u, -1, d) % d < t:
                    j = (i+u) % d
                    ban[i] |= 1 << j
                    ban[j] |= 1 << i

        def extend(a, forbidden_pairs, remaining):
            need = m-len(a)
            if not need:
                check(a, t)
                return
            while remaining.bit_count() >= need:
                b = remaining & -remaining
                i = b.bit_length()-1
                remaining ^= b
                pair = forbidden_pairs | (1 << ((t-i) % d))
                blocked = (pair >> i) | (pair << (d-i))
                extend(a+(i,), pair, remaining & ~(blocked | ban[i]))

        # Multiplicity is allowed, so two old terms can also be identical.
        possible &= ~(3 | ban[0] | ban[1] | (7 << (t-2)))
        extend((0, 1), 3 << (t-1), possible)
    return sorted(found)


def extra(d, m):
    """Supports P union {e} with |P|=m and only 3e giving the target."""
    def extend(c, rest):
        if len(c) == m:
            if gcd(d, *c) == 1:
                yield c
            return
        for j, x in enumerate(rest[:len(rest)-m+len(c)+1]):
            forbidden = {(-x-y) % d for y in c+(x, 0)}
            yield from extend(c+(x,), tuple(y for y in rest[j+1:]
                                             if y not in forbidden and (2*y+x) % d))

    # Translate e to zero. The other letters cannot sum to zero in 1, 2 or 3 terms.
    units = [u for u in range(1, d) if gcd(d, u) == 1]
    seen = set()
    start = tuple(y for y in range(1, d) if 2*y % d and 3*y % d)
    for c in extend((), start):
        if c in seen:
            continue
        for u in units:
            seen.add(tuple(sorted(x*u % d for x in c)))
        ordinary = set()
        for x in c:
            if (3*x) % gcd(d, 420):
                continue
            t = -3*x % d
            a = tuple(sorted((i-x) % d for i in c+(0,)))
            assert all((i+j+k-t) % d for i, j, k in combinations_with_replacement(a, 3)
                       if i != j or j != k or i != -x % d)
            rep = min((tuple(sorted(i*u % d for i in a)), t*u % d, -x*u % d)
                      for u in units)
            if rep not in ordinary:
                ordinary.add(rep)
                yield rep


def case(d, a, t, e, x, r, keep):
    """Exclude the support a. At a retained case only exclude lambda >= 1/2."""
    m = len(a)
    pos = {i: j for j, i in enumerate(a)}
    letters = a[1:]
    assert a[0] == 0
    assert t not in a and 0 < t < d
    W = {i: pos[i]+m-1 for i in letters}
    W[0] = 0                 # column zero is lambda
    cap = m-d*r
    cost = {j: 1 for j in W.values()}
    rows = [({0: 1}, 1)]
    for i in letters:
        rows.append(({W[i]: 1}, 1))
        rows.append(({pos[i]: 1, W[i]: -1}, 0))
    for i, j in combinations_with_replacement(letters, 2):
        k = (i+j) % d
        for v in [pos, W]:
            if k in pos:
                if k or v is W:
                    rows.append((lin((1, v[k]), (-1, v[i]), (-1, v[j])), 0))
            else:
                rows.append((lin((-1, v[i]), (-1, v[j])), -1))
    if e:
        f = 4 if d in (8, 11) else 2
        rows.append(({pos[e]: f-1, W[e]: -f}, -1))

    def words():
        for j in range(1, 9 if m <= 6 else 6 if m <= 10 else 5):
            for c in combinations_with_replacement(letters, j):
                if sum(c) % d == t:
                    yield c

    dense = [({0: 1}, F(1, 2))]
    sparse = [({0: -1}, F(-1, 2))]
    for c in words():
        dense.append((lin((-2, 0), *((-1, pos[i]) for i in c)), -x))

    def test(extra):
        return exclude(rows+extra, cost, cap)

    def width(c, extra):
        assert len(c) == 4 and sum(c) % d == t
        if not test(extra+[({0: -1}, -1)]):  # Need a positive multiple within the cutoff.
            return False
        u = [(-1, W[i]) for i in c]
        v = [(1, pos[i]) for i in c]
        if not test(extra+[(lin(*u), -x)]):
            return False
        if not test(extra+[(lin(*u, *u, *v, (-1, 0)), -4),
                           (lin(*u, *v), x-4)]):
            return False
        for half in [v[:2], v[2:]]:
            if not test(extra+[(lin(*u, *half), -2)]):
                return False
        return True

    count = 0
    for extra in ([sparse] if keep else [sparse, dense]):
        if test(extra):
            continue
        assert any(width(c, extra) for c in words() if len(c) == 4), (d, a, t, e, extra[0])
        count += 1
    return count


CUTS = [(F(79, 14), F(280, 79)), (F(307, 55), F(3080, 921)),
        (F(67, 12), F(220, 67))]


def check():
    totals = [[0, 0, 0, 0] for _ in CUTS]
    Q = CUTS[0][0]
    assert 3*21+2 >= 23*Q/2 and Q < 6
    for s in range(1, 21):
        for d in range(3*s+2, ceil((s+2)*Q/2)):
            if 420 % d == 0:
                continue
            if 2*d < (s+1)*Q:
                assert (s, d) in [(2, 8), (3, 11)] and s+2-2*d/Q < F(3, 2)
            plain = [(a, t, 0) for a, t in failures(d, s+1)]
            more = []
            if d > 3*s+3:
                assert d in (8, 11, 13, 16, 19, 22, 25, 31)
                assert d-3*s == (5 if d in (8, 11) else 4)
                more = list(extra(d, s+1))

            for i, (q, x) in enumerate(CUTS):
                if 2*d >= (s+2)*q:
                    continue
                totals[i][0] += len(plain)
                totals[i][1] += len(more)
                for a, t, e in plain+more:
                    # A proper quotient with threefold failure is handled
                    # earlier by choosing the least obstructing order.
                    if (i and d == 22 and not e and t % 11 == 10
                            and {j % 11 for j in a} == {0, 1, 2, 3}):
                        totals[i][3] += 1
                        continue
                    keep = (not e and
                            ((i and d == 11 and t == 10 and a in ((0, 1, 2), (0, 1, 2, 3)))
                             or (i == 2 and d == 13 and t == 12 and a == (0, 1, 2, 3))))
                    totals[i][2] += case(d, a, t, e, x, 1/q, keep)
                    totals[i][3] += int(keep)
    for i, (ordinary, additional, words, kept) in enumerate(totals):
        print(f"Cut {i+1}  ordinary {ordinary}  additional {additional}"
              f"  word tests {words}  set aside {kept}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
