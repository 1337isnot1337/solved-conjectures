"""Exact finite inequalities (6), (7) for Finch's discrete problem.

Run with Python 3. Neither a floating-point comparison nor a numerical
optimizer is used. The proof in PROOF.md treats m >= 256 separately.
"""

from fractions import Fraction as F

SCALE = 10**10


def upper_h(n):
    b = n.bit_length() - 1
    r = F(n - 2**b, n + 2**b)
    log_upper = F(25*b, 36) + 2*r + 2*r**3 / (3*(1-r*r))
    return (1 + log_upper) / n


def q_values(limit):
    q = [0, 1, 2]
    j = 1
    for n in range(3, limit + 1):
        while (j+2)*q[j+1] - (j+1)*q[j] <= n:
            j += 1
        q.append((j+1)*(n-q[j]))
    return q


def short(q, m, h, B, D):
    # Left side exceeds M_h (X - Y_h), with positive denominators cleared.
    d = q[h] - q[h-1]
    v = h*(h+1)*d
    left = (h-m)*(m+h+1) * 2*D*D*v
    right = ((h+1)*q[h]+m*q[m-1]) * (2*D+m+h+1) * (B*v-D*(h*d+q[h]))
    return left > right


def check():
    # K <= 8*255. No q_i beyond 4000 is needed, even when L > 4000.
    q = q_values(4000)
    if q[:11] != [0, 1, 2, 4, 6, 9, 12, 15, 18, 21, 24]:
        raise ArithmeticError("sequence")
    totals = [0]
    for v in q[1:]:
        totals.append(totals[-1] + SCALE//v)

    checked = shortened = 0
    worst = None
    for m in range(3, 256):
        Q = q[m-1]
        L = (m+1)*q[m]-m*Q+1
        B = {3: 30, 4: 54, 5: 96}.get(m, L)
        D = m*(B-Q)
        K = min(L, 8*m)
        for h in range(m+1, K):
            if not short(q, m, h, B, D):
                K = h
                shortened += 1
                break
            checked += 1

        P = max(L-1, min(4000, Q+4*m*(L-1-Q)))
        if not (m < K <= L <= B and P >= L-1 and D > 0):
            raise ArithmeticError(("indices", m))

        line = 0
        for i in range(L, P+1):
            den = m*(i-Q)
            line += (SCALE + den-1)//den
        T = max(upper_h(m) + upper_h(L+1) + F(1, 4*m*m), F(line, SCALE))
        weight = 1 + F(m+K+1, 2*D)
        upper = weight*(F(B, D)-F(1, K)) + T
        lower = F(totals[K-1]-totals[m-1], SCALE)
        if L <= P:
            lower += F(totals[P]-totals[L-1], SCALE)
        if lower <= upper:
            raise ArithmeticError(("inequality (7)", m, K, L, P, lower, upper))
        gap = m*(lower-upper)
        if worst is None or gap < worst[0]:
            worst = (gap, m)

    print("PASS: 253 first deviations, (6) comparisons:", checked,
          "shortened cutoffs:", shortened)
    print("Smallest scaled gap in (7) at m =", worst[1],
          "floor in millionths:", (10**6*worst[0])//1)


if __name__ == "__main__":
    check()
