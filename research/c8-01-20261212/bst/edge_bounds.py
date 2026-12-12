"""Exact checks near a row or column. Standard library only."""
from fractions import Fraction
from functools import cache
from math import comb, factorial, isqrt

LOW = 181
SPLIT = 3600
END = 256**2 - 1
UNIT = 10**6


def check(condition, *context):
    if not condition:
        raise ArithmeticError(context)


def cap(n):
    return min(n // 15, isqrt(9*n)//2)


def ceiling(a, b):
    return (a + b - 1)//b


def partitions(bound):
    # Euler's pentagonal recurrence.
    terms = []
    k = 1
    while k*(3*k - 1)//2 <= bound:
        for delta in (-1, 1):
            terms.append((k*(3*k + delta)//2, 1 if k % 2 else -1))
        k += 1
    p = [1] + [0]*bound
    for n in range(1, bound+1):
        val = 0
        for i, sign in terms:
            if i > n:
                break
            val += sign*p[n-i]
        p[n] = val

    # Self-conjugate partitions. Gauss's triangular-number identity.
    odd = [0]*(bound+1)
    k = 0
    while k*(k+1)//2 <= bound:
        j = k*(k+1)//2
        for i in range((bound-j)//4 + 1):
            odd[j+4*i] += p[i]
        k += 1
    return p, odd


@cache
def short_words():
    # T_u counts the subsets of weight <= u for derangements of size < 2u.
    m = cap(SPLIT)
    a = [[0]*(m+1) for _ in range(2*m)]
    a[0][0] = 1
    for j in range(2, 2*m):
        for n in range(j, 2*m):
            for i in range(min(m, n)+1):
                a[n][i] += a[n-j][i]
                if i >= j:
                    a[n][i] += a[n-j][i-j]
    return [sum(sum(row[:u+1]) for row in a[:2*u]) for u in range(m+1)]


@cache
def marked(x):
    # a[i] is i! times the coefficient of t^i in prod(1-x*t^j/j)^(-1).
    m = min(cap(SPLIT), SPLIT//max(1, x-1))
    a = [1] + [0]*m
    for j in range(2, m+1):
        factor = factorial(j-1)*x
        for i in range(j, m+1):
            a[i] += a[i-j]*comb(i,j)*factor
    for i in range(1, m+1):
        a[i] += i*a[i-1]
    return a


@cache
def loss(x, m):
    # All n with ceil(n/m)=x use the smallest available denominator.
    low = max(LOW, 15*m, ceiling(4*m*m, 9), (x-1)*m+1)
    a = marked(x)
    total = 0
    falling = power = 1
    for u in range(1, m+1):
        falling *= m-u+1
        power *= low-m+1
        numerator = 68**u * (m-u)**(m-u) * comb(x+u,u) * a[u]
        denominator = 25**u * m**(m-u) * (x+1) * factorial(u)
        total += ceiling(UNIT * falling * (numerator + denominator*u*short_words()[u]),
                         denominator*power)
    return total


def long_check(k, m, q):
    # k^2 <= n < (k+1)^2. Upper bound the exponent in units of 1/64.
    b = k+1
    v = min(isqrt((80*b)**2//m), isqrt(160**2*b)) + 1 + max(0, 16*b-64*m)
    whole, part = divmod(v, 64)
    top = 9 * 68**whole * 1024**16
    bottom = 25**whole * (1024-part)**16
    check(6*q*k*k*bottom >= 5*comb(k*k, m)*b*b*(2*bottom+3*top),
          "large discrepancy", k, m)


def verify(bound):
    p, odd = partitions(bound)
    check(all(odd[i] for i in range(LOW, bound+1)), "defect zero")
    # q_m = [x^n] D(x) (x/(1-x))^m. Accumulate prefix sums in place.
    minimum = [(0, 1)]*(SPLIT+1)
    for m in range(1, cap(bound)+1):
        first = max(LOW, 15*m, ceiling(4*m*m, 9))
        for seq, top, bottom in ((odd, 1, 10), (p, 7, 50)):
            total = 0
            for n, value in enumerate(seq):
                if n >= first and value*bottom > total*top:
                    raise ArithmeticError("ratio", n, m)
                seq[n], total = total, total+value
        for n in range(first, SPLIT+1):
            num, den = minimum[n]
            b = comb(n, m)
            if not num or num*b > odd[n]*den:
                minimum[n] = num, den = odd[n], b
            cost = loss(ceiling(n, m), m)
            check(6*num*UNIT >= 5*den*(2*UNIT + 3*cost), "discrepancy", n, m, cost)
        if bound > SPLIT:
            for k in range(isqrt(max(first, SPLIT+1)), isqrt(bound)+1):
                long_check(k, m, odd[k*k])
        if m in (12, 20, 30, 40, 50, 70, 90, 120, 180, 250, 300, 350):
            print("Passed through", m, flush=True)
    print("Ratio and discrepancy checks through", bound, "passed.")


if __name__ == "__main__":
    for r, stride in ((Fraction(1, 10), False), (Fraction(7, 50), True)):
        lower = (1-r)**2
        for j in range(2, 5):
            lower *= 1 - (2*r**(j-1) + r**(2*j-1))/(j if stride else 1)
        lower *= 1 - (2*r**4/(1-r) + r**9/(1-r*r))/(5 if stride else 1)
        check(lower > Fraction(5, 8), "marked terms")
    verify(END)
