"""Exact checks for the auxiliary inequalities, not a proof of the theorem."""
from fractions import Fraction as F
from random import Random


def main():
    rng = Random(657)
    for _ in range(2000):
        a = F(rng.randint(-80, 80), 100)
        b = F(rng.randint(-80, 80), 100)
        if a*a + b*b > 1:
            continue
        h = 1-a
        assert (a-1)**2 + b*b <= 2*h
        k = rng.randint(1, 20)
        losses = [rng.randrange(k + 1) for _ in range(k)]
        # Curvature split on opposite intervals sampled on a discrete cycle.
        rho = losses + [k-r for r in losses]
        w = rng.randint(1, k)
        sums = [sum(rho[(i+j) % (2*k)] for j in range(w)) for i in range(2*k)]
        for i in range(k):
            assert sums[i] + sums[i+k] == k*w
        assert min(sums) <= F(k*w, 2) <= max(sums)
        # Translating the discrete profile continuously with linear interpolation
        # attains its midpoint through some crossing.
        assert any((2*a0-k*w)*(2*a1-k*w) <= 0
                   for a0, a1 in zip(sums, sums[1:] + sums[:1]))
        full = rng.randint(1, 100)
        missed = rng.randint(0, full)
        kept = set(rng.sample(range(full), full-missed))
        cutoff = rng.randint(0, full)
        assert full-cutoff <= len([k for k in kept if k >= cutoff])+missed
    print("Passed exact cap, opposed-window, and palette-budget checks.")


if __name__ == "__main__":
    main()
