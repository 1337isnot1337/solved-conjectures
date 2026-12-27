"""Exhaustive integer check for a packing bound on planar 1-sets.

The certificate is the subdivision itself. Any undecided box is an error.
No third-party libraries or floating point operations are needed.
"""

from collections import Counter
from functools import lru_cache
from math import isqrt
from typing import NamedTuple

class Triangle(NamedTuple):
    opposite: tuple
    lower: int
    radii: tuple
    points: tuple
    gap: tuple
    half: tuple
    twice_mean: int

N = 10**8
C = 1370 * N // 1000
UNIT = (N, N)
ZERO = (0, 0)
DIRECTION = (-N, N)


def meet(x, y):
    lo, hi = max(x[0], y[0]), min(x[1], y[1])
    if lo > hi:
        raise Empty
    return lo, hi


class Empty(Exception):
    pass


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def neg(x):
    return -x[1], -x[0]


def norms(x):
    return max(0, x[0], -x[1]), max(-x[0], x[1])


def mul(x, y):
    a, b = x
    c, d = y
    products = (a*c, a*d, b*c, b*d)
    return min(products) // N, -(-max(products) // N)


def dist(x, y):
    a, b = norms(x)
    c, d = norms(y)
    return isqrt(a*a + c*c), isqrt(b*b + d*d) + 1


def complement(x):
    lo, hi = norms(x)
    return isqrt(N*N-hi*hi), isqrt(N*N-lo*lo)+1


def on_circle(u, v):
    # Intersect a component with the information from the other.
    a, b = complement(v)
    if u[0] > -a:
        return meet(u, (a, b))
    if u[1] < a:
        return meet(u, (-b, -a))
    return meet(u, (-b, b))


def directions(t, a, b, l, orientation):
    def horizontal(r):
        return N * (r*r-N*N) // (r*r+N*N)

    def vertical(r):
        return 2*N*N*r // (r*r+N*N)

    lo, hi = norms(t)
    u = horizontal(lo), min(N, horizontal(hi)+1)
    candidates = [vertical(z) for z in (*t, -N, N) if t[0] <= z <= t[1]]
    v = min(candidates), min(N, max(candidates)+1)

    def cosine(x, y, z):
        return N * (x*x+y*y-z*z) // (2*x*y)

    co = meet(DIRECTION, (cosine(a[0], b[0], l[1]),
                          cosine(a[1], b[1], l[0])+1))
    si = complement(co)
    if orientation < 0:
        si = neg(si)
    yield u, v
    yield add(mul(u, co), neg(mul(v, si))), add(mul(v, co), mul(u, si))


@lru_cache(maxsize=4096)
def triangle(box, orientation):
    l, a, b, t = box
    side = l, b, a
    lower = max(l[0], sum(x[0] for x in side) // 2)
    upper = (1 + sum(x[1] for x in side)) // 2
    radius = tuple(min(N, upper-x[0]) for x in side)
    mean2 = 2*(a[1]**2+b[1]**2)-l[0]**2
    if mean2 < 0:
        raise Empty
    twice_mean = isqrt(mean2)+1
    points = [(ZERO, ZERO)]
    gap = [UNIT]
    half = [N // 2]
    for length, (u, v) in zip((a, b), directions(t, a, b, l, orientation)):
        u = meet(u, (-N, (length[1]+1) // 2))
        v = meet(v, DIRECTION)
        u = on_circle(u, v)
        v = on_circle(v, u)
        x, y = mul(u, length), mul(v, length)
        points.append((x, y))
        upper_root = isqrt(N*N+length[1]**2-2*N*x[0])+1
        gap.append(meet((N, upper_root), dist(add(UNIT, neg(x)), y)))
        half.append(isqrt((N//2)**2+length[1]**2-N*x[0])+1)
    return Triangle(side, lower, radius, tuple(points), tuple(gap), tuple(half), twice_mean)


def distances(red, blue):
    d = [blue.gap]
    for i in (1, 2):
        row = [red.gap[i]]
        for j in (1, 2):
            x, y = red.points[i]
            u, v = blue.points[j]
            r, s = red.opposite[3-i][1], blue.opposite[3-j][1]
            box_distance = dist(add(UNIT, neg(add(x, u))), add(y, v))
            upper = min(red.half[i]+blue.half[j], red.gap[i][1]+s, blue.gap[j][1]+r)
            row.append(meet(box_distance, (N, upper)))
        d.append(row)
    return d


def extra(x):
    return (C-N)*x // N


def four(A, B, d, e):
    l, m = A.opposite[0][0], B.opposite[0][0]
    twice = 2*extra(l+m)
    # Each opposite sum and each row or column has two independent bounds.
    if (max(d[1][1][1]+d[2][2][1], d[1][2][1]+d[2][1][1]) >= l+m+twice
            and (2*N+A.twice_mean+B.twice_mean)**2+(l+m)**2 >= (l+m+twice)**2):
        return False
    for P, Q, t, matrix in ((A,B,m,d), (B,A,l,e)):
        for i in (1, 2):
            cap = 2*N+t+twice
            if (matrix[i][1][1]+matrix[i][2][1] >= cap and
                    (2*N+2*P.opposite[3-i][1]+Q.twice_mean)**2+t**2 >= cap**2):
                return False
    return True


def five(A, B, d):
    z, lower, radii = (A.opposite, A.lower, A.radii)
    E = [max(d[i][j][1]-z[i][0] for i in range(3)) for j in range(3)]
    V = [max(N, min(d[i][j][0]-radii[i] for i in range(3))) for j in range(3)]
    if E[0] < extra(lower+N):
        return True
    for k, (i, j) in enumerate(((1, 2), (0, 2), (0, 1))):
        t = B.opposite[k][0]
        h = extra(lower+t)
        if k and lower+t+h <= 2*z[0][1]:
            continue
        if (max(E[i], E[j]) < t+h and E[i]+E[j] < t+2*h
                and E[i] < h+V[j] and E[j] < h+V[i]):
            return True
    return False


def split_fits(x, y, length):
    """Some radii in [0,N] adding to length are strictly below x,y."""
    return min(x, y) > length - N and x+y > length



def extend(s, a, side, cap, target, blue):
    """Test a split at radius s, with supported distance >= a from p."""
    l, L = side
    if not 0 < s <= l or not 2*max(L, blue) < target:
        return False
    x, X = l-s, L-s
    delta = max(0, s-a)
    g = N*delta//(C-N)+1
    if (g > N or g+delta > s or X+g+delta > cap
            or 2*L+2*g+delta >= target+g+extra(g)
            or (s > N and 2*blue+g > target)):
        return False
    diff = max(0, isqrt((2*x+delta)*N)-isqrt(delta*N)-1)
    r = 2*g+delta
    return (2*s-delta)*diff**2 > N*r*(2*X+r)


def split(A, B, d):
    """Use one endpoint of a nearly diametral pair to extend an edge."""
    M = B.opposite[0][1]
    R = B.lower
    E = [max(d[i][j][1]-B.opposite[j][0] for j in range(3)) for i in range(3)]
    V = [max(N, min(d[i][j][0]-B.radii[j] for j in range(3))) for i in range(3)]
    for k, side in enumerate(A.opposite):
        l, L = side
        h = extra(l+R)
        for i, f in (((k+1)%3, (k+2)%3), ((k+2)%3, (k+1)%3)):
            s = max(1, E[f]-h+1)
            if s <= V[i] and extend(s, l+h-E[i], side, V[f], l+R+h, M):
                return True

    # Alternative opposite packing, variable radii at the blue children.
    l, L = A.opposite[0]
    m = B.opposite[0][0]
    t = l+m+extra(l+m)
    p, q = ((d[i][1][1], d[i][2][1]) for i in (1, 2))
    def limit(row):
        return min(t-M+N-max(row), t-(M+sum(row)+1)//2)
    mixed = 2*t-M-max(p[0]+q[1], p[1]+q[0])
    for first, second in ((p, q), (q, p)):
        low = max(L-N, L-limit(second)+1)
        hi = limit(first)
        pivot = min(N, max(low, hi+L-mixed))
        for s in (N, pivot, 9*N//10, 8*N//10, 7*N//10, 6*N//10, low):
            if low <= s <= N:
                a = min(hi, mixed-L+s)-1
                if extend(s, a, A.opposite[0], N, t, M):
                    return True
    return False



def far_bound(s, D, py, qy, pq):
    """Lower bound on |z-q| if |z-p| <= s and |z-y| >= D."""
    ans = max(0, D-qy, pq-s)
    for a in range(1, 8):
        b = 8-a
        m = (isqrt(max(0, 8*b*py**2+8*a*qy**2-a*b*pq**2))+8)//8
        square = (64*max(0, D-m)**2-8*b*s*s+a*b*pq**2)//(8*a)
        if square > ans**2:
            ans = isqrt(square)
    return ans


def marked(A, B, d):
    """Force the first endpoint to be far from a specified blue child."""
    l, L = A.opposite[0]
    m, M = B.opposite[0]
    t = l+m+extra(l+m)
    R = A.lower
    E = [max(d[i][j][1]-A.opposite[i][0] for i in range(3)) for j in range(3)]
    for p in (2, 1):
        f = 3-p
        cap = max(N, min(d[f][j][0] for j in (1, 2))-N)
        for j in (1, 2):
            v = 3-j
            py, fy = d[p][j][1], d[f][j][1]
            for s in (N, 9*N//10, 8*N//10, 7*N//10, 6*N//10, N//2, 4*N//10):
                if L-s > N:
                    continue
                # Both t-M and t-M-W are nondecreasing in both edge lengths.
                W = max(d[f][v][1]+l-s, d[p][v][1]+s)
                if W >= t-m+N:
                    continue
                D = min(t-m+N, 2*t-m-W)-1
                if D < fy+l-s:
                    continue
                a = D-py
                if a > s:
                    return True
                if a <= 0:
                    continue
                b = far_bound(s, D, py, fy, l)
                if b > L+s:
                    return True
                g = min(a, (a+b-L)//2, cap+a-L)
                if g > 0 and 2*L+s-a+2*g < L+m+g+extra(L+m+g):
                    limit = t+extra(g)
                    caps = [limit-max(d[f][k][1]+l-a, d[p][k][1]+s) for k in (1, 2)]
                    if split_fits(*caps, m):
                        return True
                r = A.radii
                if a <= r[p] or b <= r[f]:
                    continue
                o = far_bound(s, D, py, d[0][j][1], A.opposite[f][0])
                eps = min(N, a-r[p], b-r[f], o-r[0])
                if eps <= 0:
                    continue
                target = R+m+extra(R+m+eps)
                if s+L+N >= target:
                    continue
                caps = [min(target+eps-R-E[k], target-s-d[p][k][1]) for k in (1, 2)]
                if split_fits(*caps, m):
                    return True
    return False


def trim(block):
    l, a, b, t = block
    a = meet(a, (max(b[0], l[0]-b[1], l[0]//2), N))
    b = meet(b, (l[0]-a[1], a[1]))
    l = meet(l, (C, a[1]+b[1]))
    return l, a, b, t


def verify():
    counts = Counter()
    initial = ((C,2*N), (C//2,N), (C-N,N), (-2*N,2*N))
    todo = [(initial*2, sign, 0) for sign in (-1, 1)]
    while todo:
        box, sign, depth = todo.pop()
        counts['visited'] += 1
        if counts['visited'] > 2000000:
            raise RuntimeError(('visit limit', box, sign))
        counts['depth'] = max(counts['depth'], depth)
        try:
            r = trim(box[:4])
            s = trim(box[4:])
            r = (*r[:2], meet(r[2], (s[2][0], N)), r[3])
            s = (*s[:2], meet(s[2], (0, r[2][1])), s[3])
            A, B = triangle(r, 1), triangle(s, sign)
            d = distances(A, B)
            e = tuple(zip(*d))
        except Empty:
            counts['empty'] += 1
            continue
        if four(A, B, d, e):
            counts['four'] += 1
            continue
        if five(A, B, d) or five(B, A, e):
            counts['other'] += 1
            continue
        if split(A, B, d) or split(B, A, e):
            counts['split'] += 1
            continue
        if marked(A, B, d) or marked(B, A, e):
            counts['marked'] += 1
            continue
        box = r+s
        weights = (7, 8, 8, 5)*2
        k = max(range(8), key=lambda j: (box[j][1]-box[j][0])*weights[j])
        lo, hi = box[k]
        mid = (lo+hi)//2
        if not lo < mid < hi:
            raise RuntimeError(('unresolved', box, sign))
        for interval in ((lo, mid), (mid, hi)):
            todo.append((box[:k]+(interval,)+box[k+1:], sign, depth+1))
    print(C, N, counts)


if __name__ == '__main__':
    verify()
