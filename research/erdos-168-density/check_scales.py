"""Check both sides of exceptional rational orders by sorting literal events."""

from heapq import heapify, heappop, heappush
from math import gcd

from check import labels


def jumps(a, b, p, q, limit, side):
    # Sweep rows in the order i + (a/b) j, breaking rational ties by side*j.
    # Keep only events iq+jp <= limit. Extra events outside this triangle must
    # still be counted when the two slopes order its boundary differently.
    cutoff = limit * max(a*q, b*p) // (p*q)
    heap = [(a*j, side*j, 0) for j in range(1, cutoff//a + 1)]
    heapify(heap)
    rows = [bytearray((limit-p*j)//q + 1) for j in range(limit//p + 1)]
    counts = [1, 0, 0]
    level = 0
    while heap:
        time, signed, i = heappop(heap)
        j = abs(signed)
        for color in labels(i, j):
            counts[color] += 1
        new = min(counts)
        if i*q+j*p <= limit:
            rows[j][i] = new-level
        level = new
        if time+b <= cutoff:
            heappush(heap, (time+b, signed, i+1))
    return rows


def sample(p, q, side, n):
    # Perturbation side/(q^2 (n+1/2)). The perturbed denominator after
    # reduction exceeds every tested row index, so no further ties occur.
    a, b = (2*n+1)*q*p+2*side, (2*n+1)*q*q
    bound = (3*n+8 if side > 0 else 3*n//2+8)*p*q
    assert b//gcd(a, b) > bound//p
    assert 19*b < 12*a and 5*a < 8*b
    old = jumps(p, q, p, q, bound, side)
    new = jumps(a, b, p, q, bound, side)
    first = first_arm = bound + 1
    differences = 0
    for j in range(1, len(old)):
        if old[j] == new[j]:
            continue
        for i, (x, y) in enumerate(zip(old[j], new[j])):
            if x == y:
                continue
            differences += 1
            first = min(first, i*q+j*p)
            if side < 0 and 8*j < n*q and 5*n*p < 4*i < 7*n*p:
                assert j in (1, 3)
                assert y-x == (1 if q % 3 == 1 else -1)
                first_arm = min(first_arm, i*q+j*p)
    assert differences
    expected = 3*n*p*q//(1 if side > 0 else 2)
    # Finite sample bounds only. No claim of a uniform constant of 8.
    assert abs(first-expected) <= 8*p*q
    if side < 0:
        assert abs(first_arm-expected) <= 8*p*q
    print((p, q, side, n), "earliest iq+jp", first, "scale", expected,
          "changed jumps", differences)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    for pair in ((35, 22), (46, 29)):
        for direction in (-1, 1):
            for digit in (12, 24):
                sample(*pair, direction, digit)
