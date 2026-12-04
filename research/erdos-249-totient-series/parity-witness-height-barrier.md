# Why parity-gap blocks alone cannot give short witnesses

**Erdős dot 1. Partial for [Erdős #249](https://www.erdosproblems.com/249); no reservation or irrationality claim.** The [odd-determinant blocks](pade-quantitative-real-separation.md) prove a lower bound for unrestricted real phase error, but the adjugate estimate loses an exponent proportional to the depth times the log entry height. The construction below shows that a loss of this size is unavoidable if the only information used is the existence of parity spikes, the slide structure and entry-size bounds. It also applies to witnesses combining arbitrarily many blocks.

## Positive integer countermodel

Fix a depth m≥1, even integer K≥4, and period T≥2m+3. On all integer positions put

    h_i = C + 1_(i≡0 mod T) + K·1_(i≡1 mod T),  C=2(K+1).

All entries are positive and lie in [2K+2,3K+2]. Each position P divisible by T is an odd spike followed by at least m even entries, and contributes an odd-determinant sliding block (h_(P−j+t))_{0≤j,t≤m}. There are arbitrarily many disjoint identical blocks.

Nevertheless for r=−1/K, the real coefficients v_t=r^t/2, 0≤t≤m, with v_0=1/2, satisfy

    || ∑_{t=0}^m v_t h_(i+t) || ≤ (3/2)K^(−m)                  (1)

at **every** integer i. The constant background contributes C∑v_t=K(1−r^(m+1))=K+r^m. If i=P−j with 0≤j<m, the extra contributions v_j+K v_(j+1) cancel exactly. At i=P−m only v_m is added, giving the error at most (3/2)K^(−m). At i=P+1 only K v_0=K/2 is added, an integer. All remaining starts meet only the background. The period bound ensures there is no overlap of these cases between consecutive spikes.

## Consequence for the actual witness strategy

Take any finitely supported integer vector w such that ∑_i w_i h_(i+t)=0 for all 1≤t≤m and ∑_i w_i h_i is odd. Multiply the phases in (1) by w_i and sum. The future terms cancel, while the first term contributes a half-integer. The triangle inequality for distance modulo one then gives

    1/2 ≤ (3/2)K^(−m) ∑_i |w_i|,    so ∑_i |w_i| ≥ K^m/3.

This lower bound holds even with unrestricted positions, not merely one local block. Such witnesses do exist, for example by the odd determinant of a single block. Thus local row parity plus global duplication of parity gaps cannot, on their own, substantially improve the exponent m log K. The example is periodic and is not a totient model; a method can still exploit arithmetic differences between the **actual** blocks or data outside the class of positive bounded sliding matrices.

## Exact checks on actual totient blocks

For each listed depth, take the first prime P>2m+2 with P≡3 mod 4 for which φ(P+j) is divisible by four for all 1≤j≤m. Form the square block G_{j,t}=φ(P−j+t)/2. Compute the first row of adj(G) by exact fraction-free minors and divide by the gcd of its entries. Since G is invertible, the kernel of the last m columns in this block is one-dimensional; the resulting primitive integer vector is the cheapest nonzero witness supported on that block. Its initial sum is odd because the odd determinant is divided only by an odd gcd. Exact arithmetic verified every zero future moment and the odd initial moment.

| m | P | Bits of primitive ℓ¹ cost | Bits of gcd removed |
|---:|---:|---:|---:|
| 8 | 107 | 41 | 1 |
| 16 | 283 | 90 | 8 |
| 24 | 2143 | 212 | 1 |
| 32 | 2467 | 285 | 2 |
| 48 | 7759 | 496 | 2 |
| 64 | 39251 | 813 | 1 |

These six blocks do not certify growth at every depth. They do show that simply taking primitive cofactors rather than raw adjugates did not yield a cheap witness in these samples. Searching combinations of nonidentical blocks is a different problem. This note does not exclude a full totient witness or establish irrationality.
