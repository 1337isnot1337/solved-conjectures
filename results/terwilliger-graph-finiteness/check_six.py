"""Check the numerical inequalities in LABELS.md using rational arithmetic."""

from fractions import Fraction as F
from math import isqrt


def m(n):
    """Thousandths."""
    return F(n, 1000)


def lower_root(x):
    """A lower bound on sqrt(x) with error less than 10^-10."""
    scale = 10**10
    return F(isqrt(x * scale**2 // 1), scale)


def require(condition):
    if not condition:
        raise ArithmeticError("failed scalar comparison")


tau = F(3, 8)
cut = m(487)
g = lower_root(F(5, 144))
d = [0, 0, 0, 0, m(300), m(6500), 150]
u = [0, 0, 0, 0, m(527), m(3408), 20]
H = [0, 0, m(179), m(624), m(1075), m(2282), 10]


def check_singletons():
    c = m(433)
    # The first square decreases in g, the second increases.
    require((1 - (2+c)*g)**2 + (2+c*c)*F(5, 144) < tau)
    require(2*F(7, 12) < 1 + (1+c)*g)
    require(m(63) + m(266)*(2 + c**3) < m(617))
    require(m(94) + m(228) + m(266)*(1 + c**3) < m(617))
    require(m(520)**2 + 2*m(220)**2 + m(40)**2 < tau)
    starts = [(g, m(266)), (m(220), m(228)),
              (m(415), m(94)), (m(520), m(63))]
    for t in range(2, 7):
        for p, C in starts:
            require(C < p * m(1200)**2)
            cost = 2*lower_root((t-1)*(t-1+d[t])*C*p) - C
            require(cost >= H[t])
            if t == 4 and p < m(520):
                require(cost >= m(1135))
            if t == 5 and p == g:
                require(cost > m(2619))
    require(u[5]*(F(7, 12)+g) > m(2475))
    require(H[5]+m(60)*u[5] > m(2475))
    require(tau-m(60)**2 > m(609)**2)
    require(2*lower_root(42*m(63)*m(609))-m(63) > m(2475))
    for t in (4, 5, 6):
        require(H[t]**2 >= u[t]**2*(tau-(1-cut)**2))
    require(H[4] > u[4])


def check_coefficients():
    high = [[], [], [m(1500)], [F(1, 2), F(7, 3)],
            [-m(500), F(5, 3), m(3250)], [-m(1500), 1, m(2750), m(4200)],
            [-m(2500), F(1, 3), m(2250), m(3800), 5]]
    low = [[], [], [m(1407)], [m(505), m(2146)],
           [-u[4], m(1644), F(30324, 10000)],
           [-u[5], m(332), m(2540), m(4008)],
           [-u[6], -7, 0, m(3025), 5]]
    weights = [0, 0, m(902), m(660), m(360), m(200), 0]
    for t in range(2, 7):
        D = m(655)*(2*(t-1)-m(655))
        require(-D <= min(high[t]))
        if t >= 4:
            require(D >= 2*(t-m(3500)))
        for r in range(2, t+1):
            exact = r-1 - (F(2*(t-r)-1, r) if r < 6 else 0)
            require(exact == high[t][r-2])
            weight = weights[r]
            bound = r-1 - (2*weight*lower_root((t-r)*(t-r+d[t]))-weight**2)/r
            require(bound <= low[t][r-2])


def table_A(b, v):
    def D(t):
        return m(655)*(2*(t-1)-m(655))

    y, z, h = m(500), m(1500), m(2500)
    return [
        [m(655)**2],
        [m(1500)*b-D(2)*v],
        [7*b/3-D(3)*v, F(1, 2)],
        [m(3250)*b-D(4)*v, (3*(5*b/3-y*v)-y*(b+v))/4, F(0)],
        [m(4200)*b-D(5)*v, (4*(m(2750)*b-z*v)-z*(b+v))/5,
         (4*(b-z*v)+1)/5],
        [5*b-D(6)*v, (5*(m(3800)*b-h*v)-h*(b+v))/6,
         (3*(m(2250)*b-h*v)+m(2250)*b+(1-b)/3+F(2, 3))/6, F(1, 3)],
    ]


def table_B(b, v):
    return [
        [m(617)],
        [m(1407)*b-H[2]],
        [m(2146)*b-H[3], m(505)],
        [F(30324, 10000)*b-m(1135), F(30324, 10000)*m(480)-H[4],
         (3*(m(1644)*b-u[4]*v)-u[4]*(b+v))/4, F(0)],
        [m(4008)*b-H[5], (4*(m(2540)*b-u[5]*v)-m(2475))/5,
         (4*(m(332)*b-u[5]*v)+m(332))/5],
        [5*b-H[6], m(3025)*b-u[6]*v, F(0)],
    ]


def check_endpoints():
    strict = equal = 0
    for high, endpoints in [(True, (cut, F(1, 2))), (False, (F(5, 12), cut))]:
        for a in endpoints:
            b = 1-a
            s = 8*a*b
            w = m(1470) if high else (5*a+m(619))/s
            # v occurs only with nonpositive coefficients.
            v = lower_root(tau-b*b)
            table = (table_A if high else table_B)(b, v)
            for t, row in enumerate(table, 1):
                delta = F(0) if high else F(d[t])
                base = (1+delta/t)*a*(6-t)-(t-1)+w*(t-1-s)
                for i, term in enumerate(row):
                    value = base + term
                    require(isinstance(value, F))
                    if high and a == F(1, 2) and t == 3 and i == 1:
                        require(value == 0)
                        equal += 1
                    else:
                        require(value < -m(10) if high else value <= -m(2))
                        strict += 1
    require(equal == 1)
    print(f"Label comparison passed with {strict} strict endpoints and one equality.")


def check_halved_cubes():
    """The limiting label pattern occurs below the degree cutoff."""
    from itertools import combinations

    for n in range(6, 13):
        vertices = [x for x in range(1 << n) if x.bit_count() % 2 == 0]
        steps = [(1 << i) + (1 << j) for i, j in combinations(range(n), 2)]
        k, L = n*(n-1)//2, 2*n-4
        require(len(steps) == k)
        support = set(steps)
        for x in vertices:
            if x.bit_count() in (2, 4):
                require(sum((x ^ y) in support for y in steps)
                        == (L if x.bit_count() == 2 else 6))

        A = {0, *(x for x in steps if x & 1)}
        labels = {}
        for z in vertices:
            if z not in A:
                label = frozenset(q for q in A if (z ^ q) in support)
                if label:
                    labels[z] = label
        require(len(A) == n)
        require(set(labels.values()) == set(map(frozenset, combinations(A, 3))))
        require(len(labels) == n*(n-1)*(n-2)//6)
        for z, S in labels.items():
            adjacent = [labels[z ^ u] for u in steps if z ^ u in labels]
            require(len(adjacent) == 3*(n-3))
            require(all(len(S & T) == 2 for T in adjacent))
            # Equation (5) with d_t = 0 and the actual moment s = 2.
            F3 = 9*(n-3) - 6*(L-2)
            degree_term = sum(len(S & T)*(len(S & T)-1) for T in adjacent)
            product = sum((3-len(S & T))**2 for T in adjacent)
            require(F3 + degree_term == product)
            # The three principal cliques each have n-2 exterior points.
            require(product == 3*(n-2)-3)
    print("Halved-cube controls passed in dimensions 6 through 12.")


if __name__ == "__main__":
    check_singletons()
    check_coefficients()
    check_endpoints()
    check_halved_cubes()
