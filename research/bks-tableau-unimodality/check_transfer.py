"""Nonnegative initial coefficients of the comparison product in LARGE-TILT.md."""


def first_negative(n, top=24, degree=177):
    c = [1] + [0] * degree
    for j in range(2, top + 1):
        for i in range(j, degree + 1):
            c[i] += c[i - j]
    for j in range(top + 1, min(n, degree) + 1):
        for i in range(degree, j - 1, -1):
            c[i] -= c[i - j]
    return next((i for i, x in enumerate(c) if x < 0), None)


# Factors 1-q^j with j > 177 do not matter, so 81 <= n <= 177 covers every n >= 81.
for n in range(81, 178):
    assert first_negative(n) is None, n
print("Coefficients 0 through 177 are nonnegative for 97 values of n")
