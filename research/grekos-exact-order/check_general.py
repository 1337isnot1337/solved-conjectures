#!/usr/bin/env python3
"""Finite endpoint and guard checks for the typical-order construction (Python 3.10+).

Use the stated scales at small digit lengths. The clipped intervals below
are synthetic arithmetic inputs. No low labels, validator or basis are
constructed, and the digit lengths need not accommodate any schedules.
"""

from itertools import combinations_with_replacement, product
from math import lcm


def split(n, slots):
    q, r = divmod(n, slots)
    return [q + (i < r) for i in range(slots)]


def perturbations(m, index):
    row = [(4*m + 1)**(index*(m-1) + i) for i in range(m-1)]
    return row + [-sum(row)]


def check_cancellation():
    # Test all multisets of at most 12 terms from two displaced rows.
    # Store partial sums for each row separately to check cross-cancellation.
    m = 6
    seen = []
    for index in range(2):
        row = perturbations(m, index)
        sums = set()
        for size in range(2*m + 1):
            for slots in combinations_with_replacement(range(m), size):
                v = sum(row[i] for i in slots)
                counts = {slots.count(i) for i in range(m)}
                assert (v == 0) == (len(counts) == 1)
                sums.add(v)
        seen.append(sums)
    assert seen[0].intersection(-v for v in seen[1]) == {0}


def check_order(h, d):
    m, p = h-1, h-2
    C = J = 100*m
    M, R = m*C, 1000*h
    Q = lcm(*range(1, h*J + 1))
    perturb = [perturbations(m, i) for i in range(2)]
    peak = max(abs(v) for row in perturb for v in row)
    D = 101*m*m*R*(1 + peak)
    B = 10**6 * Q * h**3 * (C+2) * D + 1
    H = B**d
    S = sum(B**i for i in range(1, d+1))
    delta, G = D*S, Q*B*H
    L = J*G
    K = m*L - M*delta
    assert D*H <= delta < 2*D*H
    assert 100*h*C*delta < G and 4*m < delta
    assert 2*(K - p*L) > L

    # At a nonfree guard, a nonzero displaced discrepancy is a multiple
    # of R. A supplementary row has m fixed digits against at most p.
    carry = 100*h
    assert D % (m*R) == 0 and (2*m)*R*peak*(2*m) < D
    assert carry < min(R, 3*C*D, (C-2*p)*D)
    assert 2*m*(C+2)*D + M*D + carry < B//2
    assert 2*m*(2*B) + M*D + carry < carry*B

    def value(fields):
        j, weight, err = fields
        return j*G - weight*delta + err

    def boundary(fields, slots):
        parts = list(zip(*(split(x, slots) for x in fields)))
        assert sum(map(value, parts)) == value(fields)
        assert all(0 <= w <= C and abs(e) <= 1 for _, w, e in parts)
        assert all(10*G <= value(x) <= L-10*G for x in parts)
        return parts

    for slots, lo, hi, cap in [(h, J, m*J, M), (m, J//2, p*J, p*C)]:
        for fields in product((lo, lo+1, hi-1, hi), (0, 1, cap-1, cap), (-m, -1, 0, 1, m)):
            boundary(fields, slots)

    # Supplementary tops suffice all the way through the requested range.
    left, right = value((25, C, 0)), value((J-25, C, 0))
    assert 2*((K - p*L) - m*left) > L and 2*(m*right - p*L) > L
    t_min, t_max = (left + H-1)//H + 4, right//H - 4
    assert m*t_min <= (K-p*L)//H <= p*L//H <= m*t_max

    # Synthetic nominal lower/upper and complementary lower/upper fields.
    # The first case attains the 3*C gap at equal leading coefficients.
    zero, full, far = (0, 0, 0), (m*J, 0, 0), (p*J, 0, 0)
    pair = (m-3)*C
    cases = [
        (zero, (J, pair, -m), zero, far),
        ((J, pair, m), full, zero, far),
        (zero, full, (J+1, pair, -p), ((p-1)*J+2, pair, p)),
        (zero, (2*J+1, pair, 0), (J, 0, 0), ((p-1)*J+1, 0, 0)),
        ((J-1, pair, m-1), full, (1, 0, 0), far),
    ]
    if h < 7:
        # Use only cases with enough room for the two full positions.
        cases = [
            (zero, (J, pair, -m), zero, far),
            ((J, pair, m), full, zero, far),
            (zero, full, zero, far),
            (zero, (2*J-1, pair, 1), zero, far),
        ]
    result = [t_min, t_max]
    for lower, upper, a, b in cases:
        assert lower[1] + upper[1] + max(a[1], b[1]) <= pair
        assert 2*L <= value(b)-value(a)
        lows = [zero]*m if lower == zero else boundary(lower, m)
        highs = [(J, 0, 0)]*m if upper == full else boundary(upper, m)
        f, g = lower[0], upper[0]
        lo = max(value(lower), K-value(b))
        hi = min(value(upper), K-value(a))
        w = hi-lo
        assert w >= min(10*m*G, 2*L, G//2, 3*C*delta-2*m) >= 4*m*H
        top = w//(2*H)
        reach = (top+1)*H-1
        assert reach <= w and 2*reach >= w-1
        result.append(top)
        for side, (end, opposite, nominal) in enumerate([(lo, b, lows), (hi, a, highs)]):
            starts = list(map(value, nominal))
            if sum(starts) != end:
                j, weight, err = m*J-opposite[0], M-opposite[1], -opposite[2]
                assert f < j <= g and weight-upper[1] >= 3*C
                starts = []
                for low, high, e, r in zip(lows, highs, split(err, m), perturb[side]):
                    if j < g:
                        assert Q % (g-f) == 0
                        lead = Q*low[0] + Q//(g-f)*(high[0]-low[0])*(j-f)
                        alpha = D//m * weight
                    else:
                        lead = Q*high[0]
                        alpha = D*high[1] + D//m * (weight-upper[1])
                    assert alpha <= (C+1)*D
                    alpha += R*r
                    assert abs(alpha) <= (C+2)*D and alpha % R == 0
                    z = lead*B*H - alpha*S + e
                    assert value(low)+2*H <= z <= value(high)-2*H
                    starts.append(z)
                assert sum(starts) == end

            caps = []
            for z, low, high in zip(starts, lows, highs):
                room = z-value(low) if side else value(high)-z
                caps.append((room-(H-1))//H)
            assert min(caps) >= 0 and sum(caps) >= top
            result.extend(caps)
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check_cancellation()
    print("Displaced-row cancellation passed at h = 7")
    for order in (4, 5, 6, 7, 8, 10):
        assert check_order(order, 2) == check_order(order, 4)
        print(f"Endpoint splits, clipping, capacities and guards passed at h = {order}")
