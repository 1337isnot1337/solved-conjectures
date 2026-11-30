"""Exercise the discrete total-variation lemma with exact integer masses."""

from fractions import Fraction
from random import Random


def main():
    rng = Random(65708)
    activated = nonuniform = 0
    for _ in range(4000):
        K = rng.randrange(3, 43)
        if rng.randrange(2):
            step = rng.choice([j for j in range(1, K+1) if K % j == 0])
            r = rng.randrange(step)
            residues = {r, rng.randrange(step)}
            S = {j for j in range(K) if j % step in residues}
            weights = {j: rng.randrange(80, 84) for j in S}
        else:
            S = set(rng.sample(range(K), rng.randrange(1, K+1)))
            weights = {j: rng.randrange(1, 100) for j in S}
        total = sum(weights.values())
        M = Fraction(max(weights.values()), total)
        rows = [[weights.get((j+k) % K, 0)+weights.get((j-k) % K, 0)
                 for k in range(K)] for j in S]
        ecc = max(sum(abs(x-y) for x, y in zip(r1, r2))
                  for r1 in rows for r2 in rows)
        eps = Fraction(ecc, 4*total)
        if 4*eps >= M:
            continue
        H = {t for t in range(K) if {(s+t) % K for s in S} == S}
        assert len(S) == len(H) or len(S) == 2*len(H)
        assert Fraction(min(weights.values()), total) >= M-eps
        uniform = Fraction(1, len(S))
        variation = sum(abs(Fraction(w, total)-uniform) for w in weights.values())/2
        assert variation <= eps/(2*(M-eps))
        activated += 1
        nonuniform += bool(eps)
    print(f"4,000 exact weighted laws; {activated} in threshold, {nonuniform} nonuniform")


if __name__ == "__main__":
    main()
