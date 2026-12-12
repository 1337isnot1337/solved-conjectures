"""Exact checks for the two matching models. Run with Python 3."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod


def matchings(n, edges):
    def visit(i, used, chosen):
        if i == n:
            yield chosen
            return
        yield from visit(i + 1, used, chosen)
        for e in edges:
            a, j = e
            if a == i and j not in used:
                yield from visit(i + 1, used | {j}, chosen + (e,))
    yield from visit(0, set(), ())


def measure(weights):
    total = sum(weights.values())
    return lambda f: sum(w * f(m) for m, w in weights.items()) / total


def check(B):
    n, m = len(B), len(B[0])
    b = {(i, n+j): B[i][j] for i in range(n) for j in range(m) if B[i][j]}
    V = sorted({v for e in b for v in e})
    s = {i: sum(b[e] for e in b if i in e) for i in V}
    assert all(0 < a <= 1 for a in s.values())
    M = list(matchings(n, b))
    holes = {a: set(V).difference(*a) for a in M}
    weight = {a: prod((b[e] for e in a), start=Q(1)) for a in M}
    for t in (Q(1, 9), Q(2, 5), Q(1, 2)):
        d = {i: 1-t*s[i] for i in V}
        w = {(i,j): t*b[i,j]/d[i]/d[j] for i,j in b}
        E = measure({a: weight[a]*t**len(a)*prod(d[i] for i in holes[a]) for a in M})
        p = {e: E(lambda a: e in a) for e in b}
        x = {i: E(lambda a: i in holes[a]) for i in V}
        v = {i: 1-x[i]/d[i] for i in V}
        U = {a: len(a)-sum((1-d[i])/d[i] for i in holes[a]) for a in M}
        H = {a: len(a)-sum(w[e] for e in b if holes[a].issuperset(e)) for a in M}
        assert E(H.get) == 0
        assert E(lambda a: U[a]*H[a]) == sum(
            p[i,j]*(1/d[i]+1/d[j]-1) for i,j in b)
        corr = cert = Q(0)
        for i,j in b:
            xy = x[i]*x[j]
            free = E(lambda a: holes[a].issuperset((i,j)))
            assert w[i,j]*free == p[i,j]
            rho = 1-xy/free
            assert p[i,j] <= rho < 1
            corr += p[i,j]*(rho*(x[i]+x[j])/xy-w[i,j])
            R = (rho*(rho+x[i]+x[j]-1)
                 + 2*(x[j]*v[i]**2/(1-x[i])+x[i]*v[j]**2/(1-x[j]))
                 + 3*(d[i]+d[j])*v[i]*v[j]-3*rho*(d[j]*v[i]+d[i]*v[j]))
            assert R >= rho**2/33
            cert += p[i,j]*(R+(rho-p[i,j])*(1-rho))/xy
        assert E(lambda a: H[a]**2) == (
            sum(p.values())+sum((1-x[i])**2/x[i] for i in V)-corr)
        assert cert == corr-sum(v[i]**2/x[i] for i in V)
        # Directly propagate degree-two Taylor coefficients of the matching sum.
        Z = [Q(0)] * 3
        for a in M:
            q = [weight[a], Q(0), Q(0)]
            for c, slope in [(t, 1)]*len(a)+[(d[i], -s[i]) for i in holes[a]]:
                q = [q[0]*c, q[1]*c+q[0]*slope, q[2]*c+q[1]*slope]
            Z = [a+b for a,b in zip(Z, q)]
        curvature = t**2*(2*Z[2]/Z[0]-(Z[1]/Z[0])**2)
        assert curvature == cert+E(lambda a: (U[a]-H[a])**2)-E(U.get)**2
        assert curvature >= cert >= sum((t*z)**3 for z in b.values())/50

    if n != m or len(V) < 2*n or min(s.values()) != 1:
        return False
    ordinary = measure({a: weight[a]*2**len(a) for a in M})
    delta = ordinary(len)/n-Q(1,2)
    h = (ordinary(lambda a: len(a)**2)-ordinary(len)**2)/n
    assert h >= Q(1,6)-delta/9 and n*delta*24 >= sum(z*z for z in b.values())
    weights = {a: weight[a]*factorial(n-len(a))*n**len(a) for a in M}
    finite = measure(weights)
    r = finite(len)-Q(n,2)
    assert n*delta <= 2*h+(1-2*h)*r
    p0 = p2 = 0
    for pi in permutations(range(n)):
        q = [Q(1), Q(0), Q(0)]
        for i,j in enumerate(pi):
            c, slope = (Q(1,n)+B[i][j])/2, B[i][j]-Q(1,n)
            q = [q[0]*c, q[1]*c+q[0]*slope, q[2]*c+q[1]*slope]
        p0 += q[0]
        p2 += 2*q[2]
    assert p0 == sum(weights.values())/(2*n)**n
    assert p2/p0 == 4*(finite(lambda a: (2*len(a)-n)**2)-n)
    return True


def cases():
    for a,b,c,d in product(range(5), repeat=4):
        if max(a+b,c+d,a+c,b+d) <= 4:
            yield [[Q(a,4),Q(b,4)],[Q(c,4),Q(d,4)]]
    yield [[Q(1,3),Q(1,2),Q(1,6)],[Q(0),Q(1,4),Q(3,8)]]
    for n in range(3,7):
        for a,b in [(1,0),(0,1),(2,3),(0,0)]:
            yield [[Q(1,6*n)+Q(a*(i==j)+b*((i+1)%n==j),6)+Q(5-a-b,6*n)
                    for j in range(n)] for i in range(n)]


if __name__ == "__main__":
    assert __debug__
    results = [check(B) for B in cases()]
    print(f"Passed {len(results)} cores at three activities and "
          f"{sum(results)} doubly stochastic midpoint checks.")
