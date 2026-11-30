"""Exact Chebyshev Fourier coefficients and reflection averaging."""

from collections import Counter

for k in range(1, 501):
    # 2(1-cos beta) U_{k-1}; remove the common factor -k/(2R).
    c = Counter()
    for j in range(-(k-1), k, 2):
        c[j] += 2
        c[j-1] -= 1
        c[j+1] -= 1
    assert c[k] == -1
    assert c[0] == (2 if k % 2 else -2)

for q in range(3, 61, 2):
    coeff = [2 * j - (q - 1) for j in range(q)]
    assert sum(coeff) == 0
    for i in range(q):
        assert sum(coeff[(2 * center - i) % q]
                   for center in range(q)) == 0
print("Verified 500 exact harmonic identities and 29 cyclic reflection averages.")
