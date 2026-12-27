"""Integer checks for the two excess parameters in the quadrangle lift problem.

Python 3.10+, no dependencies. All polynomials in u use low degree first.
The calculation uses equations (1), (4) and (5) in parameters.md, and prints the
factors and determinants quoted in its Section 4.
"""

from math import comb, factorial, gcd, prod


def require(test):
    if not test:
        raise ArithmeticError("failed certificate equality")


def boundary():
    hits = []
    for lam in range(3, 9):
        for k in range(2, lam + 1):
            b = 2*(2*lam - 1)*(k + 1)*((4*lam + 2)*k - 1) + 2*lam + 1 - 2*k
            num = prod(2*(lam - i + 1) for i in range(1, k + 1))
            den = prod(2*i - 1 for i in range(1, k + 1))
            g = gcd(b, num**2 - den**2)
            for j in (2, 3, 5, 7, 11, 13):
                while g % j == 0:
                    g //= j
            if g > 1:
                hits.append((lam, k, g))
    print("boundary", hits)
    require(hits == [(5, 5, 193)])


def evaluate(r, u):
    """Evaluate (2B)^(4r) W_r at xy=u, x+y=A/B.

    A pair (c,d) represents c+d*z where z^2=A*z-B^2*u.
    In this ring B*x=z and B*y=A-z.
    """
    A, B = 8*u*u + 10*u + 2, 8*u + 1

    def multiply(s, t):
        a, b = s
        c, d = t
        return a*c - b*d*B*B*u, a*d + b*c + A*b*d

    def shifted(base, twice_shift, count):
        # (2B)^count times (variable + twice_shift/2)_count.
        c, d = base
        z = (1, 0)
        for i in range(count):
            z = multiply(z, (c + B*(twice_shift + 2*i), d))
        return z

    X, Y, C = (0, 2), (2*A, -2), (2*(A-B), 0)
    value, slope = 0, 0
    for i in range(r + 1):
        for j in range(r + 1):
            z = ((-1)**(i+j)*comb(r, i)*comb(r, j), 0)
            for term in (
                shifted(X, 2*r - 1, i),
                shifted(Y, 2*r - 1, j),
                shifted(X, 2*i, r-i),
                shifted(Y, 2*j, r-j),
                shifted(C, 2*(i+j), 2*r-i-j),
            ):
                z = multiply(z, term)
            s, t = shifted(C, -1, i+j)
            a, b = multiply(shifted(X, -1, i), shifted(Y, -1, j))
            h, k = multiply(z, (s - (-1)**r*a, t - (-1)**r*b))
            value += h
            slope += k
    require(slope == 0)
    return value


def trim(f):
    while f and not f[-1]:
        f.pop()
    return f


def interpolate(r):
    """The cleared polynomial has degree at most 8r."""
    values = [evaluate(r, i) for i in range(8*r + 1)]
    coeffs = [0]*len(values)
    falling = [1]
    for j in range(len(coeffs)):
        c, rem = divmod(values[0], factorial(j))
        require(rem == 0)
        for i, a in enumerate(falling):
            coeffs[i] += c*a
        # Multiply by u-j and take the next forward difference.
        falling = [a - j*b for a, b in zip([0]+falling, falling+[0])]
        values = [y - x for x, y in zip(values, values[1:])]
    return trim(coeffs)


def quotient(f, g):
    """Exact polynomial quotient in Z[u], or None."""
    a = f.copy()
    n = len(f) - len(g)
    if n < 0:
        return None
    q = [0]*(n+1)
    for i in range(n, -1, -1):
        q[i], rem = divmod(a[i+len(g)-1], g[-1])
        if rem:
            return None
        for j, b in enumerate(g):
            a[i+j] -= b*q[i]
    return None if any(a) else q


def remove(f, g):
    require(f and len(g) > 1)
    while True:
        h = quotient(f, g)
        if h is None:
            return f
        f = h


def resultant(f, g):
    """Determinant of the Sylvester matrix by fraction-free elimination."""
    a, b = len(f) - 1, len(g) - 1
    rows = [[0]*i + f + [0]*(b-1-i) for i in range(b)]
    rows += [[0]*i + g + [0]*(a-1-i) for i in range(a)]
    n = a+b
    sign, previous = 1, 1
    for i in range(n-1):
        if not rows[i][i]:
            pivot = next((j for j in range(i+1, n) if rows[j][i]), None)
            if pivot is None:
                return 0
            rows[i], rows[pivot] = rows[pivot], rows[i]
            sign = -sign
        top = rows[i]
        for j in range(i+1, n):
            row = rows[j]
            for k in range(i+1, n):
                row[k], rem = divmod(top[i]*row[k] - row[i]*top[k], previous)
                require(rem == 0)
            row[i] = 0
        previous = top[i]
    return sign*rows[-1][-1]


def primitive(f):
    """Divide by the content and make the leading coefficient positive."""
    c = gcd(*f)*(1 if f[-1] > 0 else -1)
    return [a//c for a in f]


def main():
    boundary()
    require(interpolate(1) == [])
    # Low degree first: 8u+1, 4u-3 and u+1.
    linear = ([1, 8], [-3, 4], [1, 1])
    q = {}
    for r in (2, 3, 4):
        f = interpolate(r)
        for g in linear[:3 if r == 2 else 2]:
            require(quotient(f, g) is not None)
            f = remove(f, g)
        q[r] = primitive(f)
        print("q%d" % r, q[r])
    require(q[2] == [-27, -312, -80, 4736, 1024])
    require([len(q[r]) - 1 for r in (3, 4)] == [9, 13])
    s, t = resultant(q[2], q[3]), resultant(q[2], q[4])
    print("determinants", s, t)
    g = gcd(s, t)
    print("gcd", g)
    require(s and t and g == 2**91 * 3**11 * 7**5)
    print("no common root in characteristic seventeen or larger")


if __name__ == "__main__":
    main()
