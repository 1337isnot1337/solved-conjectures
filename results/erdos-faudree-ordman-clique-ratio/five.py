"""Integer certificate for the five-cover bound in FIVE.md."""

from functools import cache
from math import comb, isqrt

Q = 3 * 10**9
S0, S1 = 2*Q//1000, 1716*Q//10000
# At s=0.002, 0.1716 and 1, in ten-thousandths.
GENERAL = (0, 3580, 14140)
CROSS = (0, 3580, 14121)
TRIPLES = (211, 2440, 9170)
C = 42*Q//1000
BETA = 3*Q//10
TOP = 501*Q//1000


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def up(n, d):
    return -(-n // d)


def root(n, d):
    return isqrt(n*Q**2 // d)


@cache
def reward(table, s):
    if s <= S1:
        lo, hi, l, r = S0, S1, table[0], table[1]
    else:
        lo, hi, l, r = S1, Q, table[1], table[2]
    return up(((hi-s)*l+(s-lo)*r)*Q, 10000*(hi-lo))


def high_bound(table, lo, hi, other_lo):
    # Upper bounds for L,B and lower bound for Z at h=1+(s+t)/2.
    r = reward(table, hi)
    lower = reward(table, lo)-1
    small = up(r*r, Q+min(lo, (lo+other_lo)//2))
    ratio = 1+root(Q+hi, Q+min(hi, (hi+other_lo)//2))
    big = up(r*ratio, Q)
    spare = max(0, min(Q+lo-big, 3*lower//2))
    m = (Q+lo)//2 - Q//3
    if r <= m:
        spare = max(spare, isqrt((Q+lo)*m)-big)
    return small, big, spare


def high_pair(first, second, cost, error, s, t, u, v):
    a, b, z = high_bound(first, s, t, u)
    x, y, w = high_bound(second, u, v, s)
    paid = cost*(s+u)//2000
    if max(a*x, b*x, a*y) > paid**2:
        return False
    return b*y <= (paid + error*isqrt(z*w)//1000)**2


def maximum(u, v2):
    # Upward bound on max_p (sqrt(C p)-v(p-u)_+)^2 with v^2 >= v2.
    if 4*u*v2 >= C*Q:
        return up(C*u, Q)
    return up((C*Q+4*u*v2)**2, 16*v2*Q**2)


def mixed_pair(table, error, q0, q1, h0, h1):
    # q is the high score, h is the center penalty capped at two.
    minimum = max(2*q0-Q, q0-Q//3)
    h0 = max(h0, minimum)
    if h0 > h1:
        return True
    # H J >= min(h,2q) max(minimum, 4q-1-h).
    # For fixed h this increases with q. On the h interval clipped
    # at 2q it is concave then increasing, so include the join.
    a, b = min(h0, 2*q0), min(h1, 2*q0)
    join = 4*q0-Q-minimum
    prod = min(h*max(minimum, 4*q0-Q-h)
               for h in [a, b, max(a, min(b, join))])
    r = reward(table, 2*q1-Q)
    gap = isqrt(prod)-r
    if gap <= 0:
        return False
    u, w = Q-q0, up(h1+Q-2*q0, 2)
    # Small neighbor penalty.
    if r*C**2*min(2*u, w)*10**6 > error**2*gap*h0*(BETA*Q-C**2):
        return False
    # Other neighbor penalties.
    v2 = 153**2*h0*Q//(40000*q1)
    val = min(maximum(u, v2), maximum(w, 4*v2))
    return r*val*Q*10**6 <= error**2*gap*(h0*Q-C*TOP)


def rectangles(test, *args, mixed=False):
    stack = [(TOP, Q, Q//6, 2*Q)] if mixed else [(S0, Q, S0, Q)]
    count = 0
    while stack:
        a, b, c, d = stack.pop()
        if test(*args, a, b, c, d):
            count += 1
            continue
        require(max(b-a, d-c) > 4, (test.__name__, args, a, b, c, d))
        if (2 if mixed else 1)*(b-a) >= d-c:
            m = (a+b)//2
            stack.extend([(a, m, c, d), (m, b, c, d)])
        else:
            m = (c+d)//2
            stack.extend([(a, b, c, m), (a, b, m, d)])
    return count


def check_pairs():
    counts = []
    for first, second, cost, error in (
        (GENERAL, GENERAL, 1530, 200),
        (GENERAL, GENERAL, 1930, 80),
        (GENERAL, GENERAL, 2050, 25),
        (GENERAL, TRIPLES, 1530, 265),
        (TRIPLES, TRIPLES, 1930, 150),
    ):
        counts.append(rectangles(high_pair, first, second, cost, error))
    for table, error in ((CROSS, 265), (TRIPLES, 150)):
        counts.append(rectangles(mixed_pair, table, error, mixed=True))
    print("Certified rectangles:", counts)


# Squared norms in thousandths.
U = [0, 1000, 596, 621, 827]
V = [0, 0, 74, 103, 70]
H = [1000-u-v for u, v in zip(U, V)]
TABLES = {(2, 2): GENERAL, (2, 3): CROSS, (2, 4): GENERAL,
          (3, 3): TRIPLES}


def price(a, b):
    # In tenths.
    return {(2, 2): 4, (2, 3): 6, (3, 2): 5}.get((a, b), 10)


def inner(a, b, d):
    g = d*root(U[a]*U[b], 10**6*a*b)
    denom = comb(a, 2)*comb(b, 2)*(5-a)*(5-b)
    count = comb(d, 2)*(5-a-b+d) + d*(a-d)*(b-d)
    if denom:
        g += count*root(V[a]*V[b], 10**6*denom)
    return g, g+d+count


def check_geometry():
    # The full type meets two labels with sum >= 0.835. For three
    # and four labels use the individual lower bound 0.410.
    for a in (2, 3, 4):
        w = (835 if a == 2 else a*410)*root(U[a], 1000*a)//1000
        require(14*14142*w >= 9*10000*Q, a)
    for a in range(1, 5):
        for b in range(a, 5):
            for d in range(max(1, a+b-5), a+1):
                if a == b == d:
                    continue
                g = inner(a, b, d)[0]
                if d > 1 or (a, b) not in TABLES:
                    require(14*14142*g >= 9*10000*Q, (a, b, d))
                    continue
                denom = root(H[a]*H[b]*price(a, b)*price(b, a), 10**8)
                values = TABLES[a, b]
                for p in (Q//2, TOP, 5858*Q//10000, Q):
                    if p <= TOP:
                        r = C*p//Q if a == b == 3 else 0
                    else:
                        r = values[1 if p < Q else 2]*(Q//10000)
                    f = max(p, 2*p-5858*Q//10000)
                    require(14*(p*Q-g*f-r*denom) <= 5*Q*Q, (a, b, p))
                require(values[0]*(Q//10000) >= (C*TOP//Q if a == b == 3 else 0),
                        (a, b))
    for vals in (TRIPLES, CROSS, GENERAL):
        require(list(vals) == sorted(vals), vals)
        for r, s in zip(vals, [S0, S1, Q]):
            require((r*(Q//10000))**2 <= s*(Q+s), vals)


def center(a):
    i = (1 << a)-1
    neighbors = [j for j in range(1, 32)
                 if (j & i).bit_count() == 1 and
                 tuple(sorted((a, j.bit_count()))) in TABLES]
    if a == 2:
        groups = [(4, [j for j in neighbors if j & k or j.bit_count() == 4])
                  for k in (1, 2)]
        groups.append((2, [j for j in neighbors if j.bit_count() >= 3]))
    elif a == 3:
        groups = [(5, [j for j in neighbors if j & k]) for k in (8, 16)]
    else:
        groups = [(10, neighbors)]
    for j in neighbors:
        require(sum(w for w, group in groups if j in group) == price(a, j.bit_count()), j)
    for _, group in groups:
        for j in group:
            b = j.bit_count()
            total = 0
            for k in group:
                if k == j:
                    continue
                c, d = k.bit_count(), (j & k).bit_count()
                require(d > 0, (i, j, k))
                high = inner(b, c, d)[1]
                cost = (Q-high)*1000//(1+root(H[b]*H[c], 10**6))
                if a == 3:
                    lower, error = {(2, 2): (2050, 25), (2, 3): (1530, 265),
                                    (3, 3): (1930, 150)}[tuple(sorted((b, c)))]
                else:
                    lower, error = (1930, 80) if cost >= 1930 else (1530, 200)
                require(cost >= lower, (i, j, k, cost))
                total += error*(85 if a == 3 and c == 2 else 100)
            require(total <= 1000*(85 if a == 3 and b == 2 else 100), (i, j, total))
    return len(groups)


if __name__ == "__main__":
    check_geometry()
    print("Verified geometry and", sum(center(a) for a in (2, 3, 4)), "neighbor cliques")
    check_pairs()
