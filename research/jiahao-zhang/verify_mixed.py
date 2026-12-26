"""Check the two-layer differences directly from the finite poset.

Only Python's standard library is needed. The proofs in MixedDifferences.lean
are uniform in the layer sizes. This small check instead tests the source
identification by inverting the reduced characteristic function.
"""

from math import comb


def below(x, y):
    """Generalized subword order for compositions of length at most two."""
    if len(x) > len(y):
        return False
    if len(x) == 1:
        return x[0] <= max(y)
    return all(i <= j for i, j in zip(x, y))


def gamma_basis(h):
    """Expand H in the basis t^k (1+t)^(degree-2k), checking every term."""
    degree = len(h) - 1
    residual = h.copy()
    result = []
    for k in range(degree // 2 + 1):
        c = residual[k]
        result.append(c)
        for j in range(degree - 2 * k + 1):
            residual[j + k] -= c * comb(degree - 2 * k, j)
    assert not any(residual)
    return result


def from_poset(size):
    """Compute H(empty,y) for every y below (size,size)."""
    indices = range(1, size + 1)
    vertices = [()] + [(a,) for a in indices]
    vertices += [(a, b) for a in indices for b in indices]
    vertices.sort(key=sum)
    mu = {}
    chow = {}
    for y in vertices:
        lower = [x for x in vertices if x != y and below(x, y)]
        mu[y] = {y: 1}
        if not y:
            chow[y] = [1]
            continue
        h = [0] * sum(y)
        for x in lower:
            # mu[y][x] stores the Möbius value on [x,y].
            gap = sum(y) - sum(x)
            chi = [0] * (gap + 1)
            for z in lower:
                if x in mu[z]:
                    chi[sum(y) - sum(z)] += mu[z][x]
            mu[y][x] = chi[0] = -sum(chi[1:])
            # Divide chi by t-1. Since reduced chi(y,y)=-1,
            # H(empty,y) = sum_{x<y} H(empty,x) reduced_chi(x,y).
            reduced = 0
            for j in range(gap - 1, -1, -1):
                reduced += chi[j + 1]
                for i, c in enumerate(chow[x]):
                    h[i + j] += c * reduced
            assert chi[0] == -reduced
        chow[y] = h
    return {y: gamma_basis(h) for y, h in chow.items()}


def check(size):
    coefficients = from_poset(size)

    def gamma(a, b, k):
        row = coefficients[tuple(x for x in (a, b) if x)]
        return row[k] if k < len(row) else 0

    def check_support(value, present):
        assert value >= 0 and (value > 0) == present

    for a in range(1, size + 1):
        for b in range(1, size + 1):
            for k in range(size + 2):
                g = gamma(a, b, k)
                delta = g - gamma(a, b - 1, k)
                mixed = delta - gamma(a - 1, b, k) + gamma(a - 1, b - 1, k)
                top = min(a, b) - int(a == b)
                check_support(g, k <= top)
                check_support(delta, 1 <= k <= top)
                check_support(mixed, 1 + int(a == b) <= k <= top)
                if k:
                    # Closed coefficient of f_(a-1) at degree k-1.
                    f = (-1) ** (k - 1) * comb(a - k, k - 1) if k <= a else 0
                    assert mixed == gamma(a - 1, b - 1, k - 1) - (f if a == b else 0)
                    if a >= 2:
                        assert abs(f) <= gamma(a - 1, a - 2, k - 1)
    print(f"PASS: incidence inversion and supports on {size**2} ordered pairs through {size}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    check(12)
