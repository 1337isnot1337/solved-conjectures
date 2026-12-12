"""Direct integer check of the period and exact elimination at ratio four."""

from fractions import Fraction
from pathlib import Path


def require(test, info):
    if not test:
        raise ArithmeticError(info)


def mul(matrix, vector):
    return [sum(a*b for a, b in zip(row, vector)) for row in matrix]


def check_matrix():
    # Twice the matrix E. Split into reflection-even and reflection-odd blocks.
    mat = [[57 if i == j else -32 if abs(i-j) == 1 else 0
            for j in range(4)] for i in range(4)]
    for sign, denom, expected in [(1, 401, 100), (-1, 4049, 356)]:
        u = [1, 0, 0, sign]
        diagonal = 57-32*sign
        require(57*diagonal-32**2 == denom > 0, (sign, denom))
        sol = [2*y for y in (diagonal, 32, sign*32, sign*diagonal)]
        require(mul(mat, sol) == [2*denom*y for y in u], sol)
        require(sum(a*b for a, b in zip(sol, u)) == expected, expected)
        require(sol[0]-sign*sol[-1] == 0, "mixed term")
    require(4-16*Fraction(100, 401) == Fraction(4,401), "even square")
    require(Fraction(39,8)-4*Fraction(356,4049) > 0, "odd square")


def check_grid(u, m):
    n = 1280*m
    N = n//4
    v = [u[i%320] if 1 <= i <= n-4 else 0 for i in range(n+1)]
    f = [0]+[v[i]-(v[i-4] if i >= 4 else 0) for i in range(1,n+1)]
    require(f[1:] == f[:0:-1] and sum(f) == 0, "reflection")
    # Recompute the triangular-kernel energy from residue prefixes.
    totals = [0]*4
    same = 0
    prefix = [0]
    for i in range(1,n+1):
        h = i % 4
        totals[h] += f[i]
        same += 2*totals[h]**2
        prefix.append(prefix[-1]+f[i])
        require(prefix[i] == sum(v[max(0,i-3):i+1]), i)
    require(totals == [0]*4 and same == 2*sum(x*x for x in v), totals)
    windows = 4*sum((prefix[min(i,n)]-prefix[max(0,i-N)])**2
                    for i in range(1, n+N))
    cross = 8*sum(prefix[d]*prefix[4*d] for d in range(1,N+1))
    terms = same, windows, cross
    require(terms == (391168*m-340, 716544*m+672, -1107728*m+2184), terms)
    require(sum(terms) == 2516-16*m, (m, terms))
    print("size", n, "terms", terms, "Q", sum(terms))


def main():
    check_matrix()
    u = list(map(int, Path(__file__).with_name("cycle320.txt").read_text().split()))
    require(len(u) == 320 and max(map(abs,u)) == 40, "vector")
    require(all(u[i] == -u[(-3-i)%320] for i in range(320)), "symmetry")
    z = [sum(u[(i-j)%320] for j in range(4)) for i in range(320)]
    sums = sum(x*x for x in u), sum(y*y for y in z), sum(
        z[i]*z[(4*i)%320] for i in range(320))
    require(sums == (48896,89568,-138466) and sum(sums) == -2, sums)
    print("period sums", sums)
    for m in (1, 2, 5, 158):
        check_grid(u, m)


if __name__ == "__main__":
    main()
