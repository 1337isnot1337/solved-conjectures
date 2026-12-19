"""Exhaustively count products as cyclic sums for small prime examples."""

from collections import Counter
from itertools import product


def check(q):
    # Build F_q[b] with b^4 = m b^2 + n.  The order test below also
    # certifies the chosen modulus by listing every nonzero element.
    squares = {x*x % q for x in range(q)}
    m, n = next((m, n) for m in range(q) for n in range(q)
                if (m*m + 4*n) % q not in squares and -n % q not in squares)
    order = q**4 - 1
    one = (1, 0, 0, 0)

    def mul(u, v):
        a, b, c, d = u
        e, f, g, h = v
        z6 = d*h
        z5 = c*h + d*g
        z4 = b*h + c*g + d*f + m*z6
        return ((a*e + n*z4) % q, (a*f + b*e + n*z5) % q,
                (a*g + b*f + c*e + n*z6 + m*z4) % q,
                (a*h + b*g + c*f + d*e + m*z5) % q)

    for gen in product(range(q), repeat=4):
        if not any(gen[::2]) or not any(gen[1::2]):
            continue
        log = {}
        v = one
        while v not in log:
            log[v] = len(log)
            v = mul(v, gen)
        if len(log) == order and v == one:
            break
    else:
        raise AssertionError("no generator")

    # alpha = b^2.  Take the positive half of the nonzero base field.
    X = [log[x, 0, 1, 0] for x in range(q)]
    Y = [(log[y, 1, 0, 0] - log[y, q-1, 0, 0]) % order
         for y in range(1, (q+1)//2)]
    P = {(x+y) % order for x in X for y in Y}
    C = {log[x, 1, z, 0] for x in range(q) for z in range(q)}
    assert len(P) == q*(q-1)//2 and len(C) == q*q
    widths = tuple(len({a % (q*q-1) for a in S}) for S in (P, C))
    assert widths == (q, (q*q+1)//2)

    def cap(A, B):
        return max(Counter((a+b) % order for a in A for b in B).values())

    caps = cap(P, P), cap(P, C), cap(C, C)
    assert all(x <= y for x, y in zip(caps, (8, 4, 2)))
    print(f"q={q:2}   projection sizes {widths}   maxima {caps}")


if __name__ == "__main__":
    for prime in (3, 5, 7, 11, 13, 17, 19, 23):
        check(prime)
