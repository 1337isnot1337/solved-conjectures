"""Recompute the identities and constants of PROOF.md. Standard library."""

from fractions import Fraction as Q
from math import factorial
from random import Random


def require(value, info):
    if not value:
        raise ArithmeticError(info)


def exact_counts(a, b, f):
    """Eliminate by grouping ax+by. Count all ordered pairs within each group."""
    groups = {}
    for i, x in enumerate(f):
        for j, y in enumerate(f):
            groups.setdefault(a * i + b * j, []).append((x, y))
    quadratic = quartic = size = 0
    for pairs in groups.values():
        for x, y in pairs:
            for u, v in pairs:
                quadratic += x*y + u*v + (x+y)*(u+v)
                quartic += x*y*u*v
                size += 1
    return quadratic, quartic, size


def triangle(a, b, f):
    n = len(f)
    return sum(
        (1 if d == 0 else 2) * (n-a*d)
        * sum(x*y for x, y in zip(f, f[b*d:]))
        for d in range(1 + (n-1)//max(a, b))
    )


def prefixes(seq):
    out = [0]
    for x in seq:
        out.append(out[-1] + x)
    return out


def energy(seq, length):
    """Window energy and the part on the two ends before weighting."""
    m = len(seq)
    p = prefixes(seq)
    all_windows = ends = 0
    if not length:
        return 0, 0
    for j in range(1, m+length):
        val = (p[min(j, m)] - p[max(0, j-length)])**2
        all_windows += val
        if j <= length or j >= m:
            ends += val
    return all_windows, ends


def check_grid(a, b, f, direct):
    n = len(f)
    N, s = divmod(n, b)
    M, F = sum(f), prefixes(f)
    X = [F[a*d] for d in range(1, N+1)]
    Y2 = [2*F[b*d]-M for d in range(1, N+1)]
    D1, D2 = triangle(a, b, f), triangle(b, a, f)
    c = 4*M**2 + 4*sum((M-x)*(M-y) for x, y in zip(X, Y2))
    if direct:
        q, q4, count = exact_counts(a, b, f)
        require(q == D1+D2+c and q4 >= 0, (a, b, n, q, q4))
    else:
        count = 0
    residue = [prefixes(f[i::b]+[0]*(N+1-len(f[i::b]))) for i in range(b)]
    S = sum(p[-1] for p in residue[s:])
    require(sum(Y2) == S, (a, b, n, "reflection"))
    require(c == 4*(N+1)*M*M-4*M*(sum(X)+S)+4*sum(x*y for x,y in zip(X,Y2)),
            (a, b, n, "cross"))
    d1twice = sum(
        (2*n-a*N)*p[-1]**2+a*sum((2*z-p[-1])**2 for z in p[1:-1])
        for p in residue
    )
    require(2*D1 == d1twice, (a, b, n, "distance"))
    window = 0
    for L, weight in [(N,b-s),(N+1,s)]:
        vals = [energy(f[i::a], L) for i in range(a)]
        E = sum(v for v, e in vals)
        window += weight*E
        if b >= 16*a and N >= 1:
            ends = sum(e for v, e in vals)
            require(a*ends >= 2*sum(x*x for x in X), (a, b, n, "windows"))
    require(window == D2, (a, b, n, "triangular"))
    if b >= 16*a and N >= 1:
        require(a*sum(x*x for x in f) <= 2*D1, (a,b,n,"gradient"))
        require(D1+D2+c >= 0, (a, b, n, "positivity"))
        if N >= 100:
            B = D2-Q(8*b,5*a)*sum(x*x for x in X)
            gint = Q(sum((2*u-M)**2+(2*u-M)*(2*v-M)+(2*v-M)**2
                         for u,v in zip(F,F[1:])),12)
            require(gint <= Q(292,1000)*b*B, (a,b,n,"integral"))
            require(sum(y*y for y in Y2) <= Q(4*96*b,1000*a)*(D1+B),
                    (a,b,n,"samples"))
    return count


def constants():
    """Rational checks for the cubic, the path bound and the final margin."""
    for r in [Q(3), Q(7,2), Q(157,40), Q(4)]:
        x = Q(5,6)
        value = 2/r*(1+2*(x*x-1)/r) + 2*r*(x*x+(1-x)**2)-8*x*(1+2*(x-1)/r)
        cubic = 13*r**3-60*r**2+38*r-11
        require(9*r*r*value == cubic, r)
        if r == Q(157,40):
            require(cubic == Q(-7391,64000), cubic)
    for p in range(1,101):
        row = max(sum(abs(p+9-2*abs(i-j)) for j in range(p)) for i in range(p))
        require(2*row <= p*p+18*p+1, p)
    require(Q(596,2048) < Q(292,1000), "path constant")
    require(sum(Q(21,2)**i/factorial(i) for i in range(12)) > 2001, "exp")
    c = Q(96,1000)
    require(Q(1001,1000)*Q(2,21) < c, "D1 margin")
    require(Q(1001,1000)*Q(292,1000)*Q(21,4) < 16*c, "B margin")
    require(16*c < Q(8,5)-Q(1,16), "final margin")


def main():
    constants()
    rng = Random(1871)
    grids = count = long = 0
    for a,b in [(1,2),(1,3),(2,5),(3,7),(1,4),(1,16),(2,33),(3,50)]:
        for n in range(2, min(55,2*b+18)):
            g = [rng.randrange(-5,6) for _ in range((n+1)//2)]
            f = g+g[:n//2][::-1]
            count += check_grid(a,b,f,True)
            grids += 1
    for a,b in [(1,16),(2,33),(3,50),(4,65)]:
        for s in (0,1,a,b//2,b-1):
            n = 100*b+s
            g = [rng.randrange(-8,9) for _ in range((n+1)//2)]
            check_grid(a,b,g+g[:n//2][::-1],False)
            long += 1
    print("ordered solutions",count,"direct grids",grids,"long grids",long)
    print("100 path bounds and all rational margins passed")


if __name__ == "__main__":
    main()
