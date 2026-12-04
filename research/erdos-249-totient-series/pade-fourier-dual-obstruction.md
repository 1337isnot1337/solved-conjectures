# A Fourier-dual obstruction for an assumed rational denominator

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The preceding [rectangular Padé construction](direct-pade-and-short-kernels.md) gives many short integer relations but cannot ensure that their evaluated ratios differ. Fourier inversion turns the failure of separation into a necessary simultaneous torus approximation. This is a different phase from the weighted local-tail phase in [Cook's first-harmonic route](https://wcook04.github.io/practical-formal-verification/papers/erdos249-totient-reasoning-surface.pdf#page=1).

## Finite test for a proposed denominator

Use positive integers m,n,H, with n≥m. For 0≤i≤n define A_i=(φ(i+1),...,φ(i+m))∈ℤ^m. Write B=(n+1)(n+m). Suppose S=a/b, in lowest terms, with

    b B' H 2^(−m) < 1,      B' = (n+1)(n+m+2).

For every r∈ℤ, there exists θ∈(ℝ/ℤ)^m satisfying

    ∑_{i=0}^n log max{1, 2(H+1) ||θ·A_i + r 2^i/b||}
        ≤ (m/2) log(1+HB).                                     (1)

Here ||u|| is distance to the nearest integer. For example, with n=m² and H=⌊2^m/m^6⌋ the condition holds eventually for every fixed b. For r=1, all but at most m/2+O(√m+log m) indices then satisfy

    ||θ·A_i + 2^i/b|| ≤ (H+1)^(−1/√m).

Thus rationality would force an exponentially accurate-in-√m fit to the prescribed phase on all but O(m) positions of a quadratic-length block. The vector θ may vary with m. Conversely, proving that (1) is impossible at even one admissible parameter choice for a given b rules out that denominator. A uniform exclusion for every b not already excluded would prove irrationality.

## Proof

Let X,Y be independent uniform random vectors from {0,...,H}^(n+1), put D=X−Y, A D=∑_i D_i A_i, and U(D)=∑_i D_i 2^i. If AD=0, the earlier Padé estimate supplies an integer V with |U(D)S−V|≤B'H2^(−m). The assumption on b forces equality, hence b divides U(D).

Define the nonnegative Fourier multiplier

    K_H(t) = |(1/(H+1)) ∑_{k=0}^H exp(2πikt)|².

By orthogonality on the m-dimensional torus,

    I_r := E[1_(AD=0) exp(2πir U(D)/b)]
         = ∫ ∏_{i=0}^n K_H(θ·A_i+r 2^i/b) dθ.

The integrals are real nonnegative; also I_r≤I_0 by the triangle inequality. Under the rationality assumption all I_r equal I_0, since b|U(D) whenever AD=0. The map X↦AX has at most (1+HB)^m possible images, so the collision probability I_0=Pr(AX=AY)≥(1+HB)^(−m) by Cauchy–Schwarz.

The geometric-sum formula and |sin πt|≥2||t|| give K_H(t)≤max{1,2(H+1)||t||}^(−2), including integer t by continuity. The continuous nonnegative product inside I_r attains a maximum at least its average I_r. Combining its lower bound there with the termwise upper bound proves (1). For the claimed exceptional-set count, each position failing the tolerance contributes more than log 2+(1−1/√m)log(H+1) to (1). Since log(H+1)=m log 2−O(log m), dividing gives the stated bound.

The same proof with H=1 and cos²(πt)≤exp(−4||t||²) gives the simpler necessary bound inf_θ∑_i ||θ·A_i+r2^i/b||²≤(m/4)log(1+B), whenever the rational gap condition holds.

## What an arithmetic proof still needs

If e_i denotes the fitted phase θ·A_i+r2^i/b, then the inhomogeneous part cancels exactly in 2e_i−e_(i+1). Outside at most twice the exceptional-set size, (1) gives a small torus norm for

    ∑_{j=1}^m θ_j [2φ(i+j)−φ(i+j+1)].

A possible way forward is a quantitative rigidity theorem for these homogeneous fits: constrain θ sufficiently to test the original prescribed phase, not just the differences. Merely solving the homogeneous fit is insufficient because the difference map kills the doubling orbit we need to distinguish. The existence of θ is a **necessary** condition, not a certificate for rationality.

## Exact finite check

For n=12, m=2, H=1, the 8,192 binary choices give 1,380 distinct moment pairs. Counting ordered collisions in each fiber yields 75,768 kernel pairs, of which 17,800 have U≡0 mod 7; a witness has U=116. Thus the equal-character-integral condition fails in that finite toy system, as the identity predicts: the sum of I_r over the seven characters counts seven times the divisible pairs after normalization by 8,192². These parameters do not meet the gap inequality for b=7 and are not themselves a denominator exclusion.

No nonvanishing theorem for the required large moment systems has been proved here. No priority claim or reservation.
