"""Integer certificate for the finite graph packing bound at C = 8."""

C = 8
N = 10_000
B = 160
P = 100


def priority_bounds(b):
    """Use the random priority lower bound, with right rectangles."""
    steps = 1000 if b < 40 else (200 if b < 60 else 100)
    scale = 10**7
    total = [0] * (b + 1)
    den = steps ** (b - 1)
    for k in range(1, steps):  # discard the final, nonnegative rectangle
        term = (steps - k) ** (b - 1)
        mass = 0
        for r in range(1, b + 1):
            mass += term
            q = scale * mass // den
            if 2 * q > scale:  # omitting other rectangles is harmless
                total[r] += q**b
            term = term * (b - r) * k // ((steps - k) * r)
        assert mass == den
    D = C * (b + 1)
    unit = steps * scale**b
    return [N * (v * D - r * unit) // (unit * D) for r, v in enumerate(total)]


def large_bounds():
    """For all degrees at least B, use the exponential moment at B."""
    weight = [0] * (B + 1)
    den = P**B
    for k in range(1, P // 2 + 1):
        moment = (P + k) ** B
        for m in range(1, B):
            if moment > den * 2**m:
                continue
            unit = den * 2 ** (m + 1)
            gain = k * (unit // P) - moment
            bound = N * (gain * C * B - (m + 1) * unit) // (C * B * unit)
            weight[m + 1] = max(weight[m + 1], bound)
    return weight


def area(b, D, weight):
    """Lower bound on C*N^2 times the integral for the best tested cutoff."""
    limits = []
    r = 0
    for j in range(1, N + 1):
        while r < b and weight[r] < j:
            r += 1
        if r == b:
            break
        right = (C * ((N - j) * D - r * N) - N * b) // (C * (b - r))
        limits.append(right)
    return max(
        sum(max(0, C * min(W, i) - N) for i in limits[:(N * D - W * b) // D])
        for W in range(6800, 8450, 50)
    )

if __name__ == "__main__":
    first = min((area(b, b + 1, priority_bounds(b)), b) for b in range(C, B))
    large = area(B, B, large_bounds())
    print("Priority method, minimum numerator and degree", first)
    print("Uniform numerator for degrees at least", B, large)
    print("Required strict lower bound", N**2)
    if min(first[0], large) <= N**2:
        raise SystemExit("insufficient area")
