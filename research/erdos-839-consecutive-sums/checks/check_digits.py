"""Check the digit-sum carry identity and the choice of block offsets."""

from math import gcd


def digit_sum(b, n):
    a = 0
    while n:
        n, r = divmod(n, b)
        a += r
    return a


carry_cases = 0
for b in range(2, 17):
    for k in range(b, 4 * b * b):
        if gcd(k, b) != 1:
            continue
        h = 0
        while b ** (h + 1) <= k:
            h += 1
        d = k // b**h
        v = ((b - d) * pow(k, -1, b * b)) % (b * b)
        u = 1 + v * b**h
        w = 1 + v * b ** (h + 2)
        assert (
            digit_sum(b, u) == digit_sum(b, w)
            and digit_sum(b, k * w) - digit_sum(b, k * u) == b - 1
        )
        carry_cases += 1
block_cases = 0
for b in range(2, 8):
    for m in range(1, 7):
        g = gcd(m, b - 1)
        for mask in range(1, 2**m):
            members = [n for n in range(1, 5000) if mask >> (digit_sum(b, n) % m) & 1]
            first_index = {}
            prefix_sum = 0
            for j, endpoint in enumerate(members):
                key = (j % b, prefix_sum % g)
                if key in first_index:
                    i = first_index[key]
                    k = j - i + 1
                    c = sum(members[i : j + 1])
                    r = digit_sum(b, endpoint) % m
                    assert (
                        k >= b + 1 and gcd(k, b) == 1 and (r - digit_sum(b, c)) % g == 0
                    )
                    break
                first_index[key] = j
                prefix_sum += endpoint
            else:
                raise AssertionError((b, m, mask))
            block_cases += 1
print(
    carry_cases, "single-carry identities;", block_cases, "residue-set block selections"
)
