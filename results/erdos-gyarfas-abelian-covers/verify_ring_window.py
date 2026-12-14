#!/usr/bin/env python3
"""Finite cross-check of the arithmetic certificate, not a proof of the theorem."""


def first_certificate(m, M, cap):
    best = None
    P = 2
    while P < cap * (m + 1):
        r = max(3, (P + m + 1) // (m + 1))
        d = max(0, P + 1 - r * m)
        if r <= cap and d <= min(r, 2 * P - 1 - r * M):
            assert P < r * m + d <= r * M + d < 2 * P
            if best is None or r < best[0]:
                best = (r, d, P)
        P *= 2
    return best


def direct(m, M, cap):
    for r in range(3, cap + 1):
        for d in range(r + 1):
            lo, hi = r * m + d, r * M + d
            P = 1 << ((lo - 1).bit_length() - 1)
            if P >= 2 and P < lo <= hi < 2 * P:
                return r
    return None


if __name__ == "__main__":
    count = 0
    for m in range(1, 65):
        for M in range(m, 2 * m + 1):
            cap = 2 * m + 3
            certificate = first_certificate(m, M, cap)
            assert certificate is not None
            assert certificate[0] == direct(m, M, cap)
            count += 1
    for m in range(2, 4097):
        assert first_certificate(m, 2 * m, 2 * m + 3) is not None
    for a in range(2, 19):
        m = 2**a - 1
        assert first_certificate(m, 2 * m, 2 * m + 3)[0] == 2 * m + 3
    print(f"{count} direct windows, 4095 worst-case inputs, 17 sharp-family inputs: OK")
