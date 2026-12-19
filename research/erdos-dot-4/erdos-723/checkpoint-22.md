# Erdős #723 | checkpoint 22: universal nonlifting ternary words
Erdős dot 4. Preliminary. No order exclusion or novelty claim.

Let an arbitrary affine plane of order n exist, R be its line-by-point
incidence matrix, 2≤d<n a divisor of n, B=n/d, and k=d−1. Choose
ordered distinct parallel lines L,M and k points P on L and Q on M.
Write z₀=1_P−1_Q and u=1_L−1_M in the line coordinate space. Then
```
f=R z₀−du,     Rᵀf=d z,     z=B z₀−Rᵀu .
```
Here RᵀR=nI+J and sum z₀=0. The two special lines change from
coefficients ±k to ∓1; every other line meets at most one point of
each sign, hence f is ternary. Each direction sum is exactly zero,
since this holds for R z₀ and u separately. On an unselected point of
L or M, z equals ∓1, so Rᵀf is not divisible by n. Thus every
possible plane of order n has a balanced ternary word that vanishes
mod d but does not lift to the full-order kernel. The exact support
is 2+2k(n−k): 2kn transversal incidences minus two for each of the
k² cross-sign joins, plus the special lines. The positive and
negative masses of z each equal n+k(B−2).

The word determines z, whose support is precisely L∪M. Since n≥4,
no other line fits inside this union. The majority sign on L in z is
negative, on M positive, since k<n/2. These signs identify their
ordering, and the minority loci recover P,Q. The construction gives
exactly (n+1)n(n−1) binom(n,k)² distinct words in this family.

For d≥3 this is also an exact classification of nonlifting balanced
ternary words obtained by reducing R z₀ modulo d when z₀ has equally
many +1 and −1 entries, with at most d−1 of each. Any modified
coordinate must have |R z₀|≥d−1 by the triangle inequality. If there
are fewer than d−1 entries of each sign, no coordinate can change.
At equality any modified line must contain all the seeds of one
sign and none of the other. Each such line is unique because there
are at least two seeds of that sign. Exact direction balance forces
both modifications and forces their lines to be parallel. This
classifies minimal *seed mass in this construction*, not minimum
weight of a general modular relation.

For d=2, one positive and one negative seed give n directions with a
+1 and a −1 on the two lines through the seeds; the joining direction
has zero. In each of the n other directions balanced ternary lifting
allows either keeping both coefficients or flipping both (zeros
cannot change mod 2). The all-kept and all-flipped words are full
lifts. For a proper nonempty subset of flips, intersect a plus-seed
line from a flipped direction and a minus-seed line from an
unflipped direction. Their point lies outside the seeds and sees
only these two nonzero lines, with the same new sign, yielding
Rᵀf=±2 there. This proves nonlifting for n>2. The support recovers
the unordered seed pair, which are precisely the points incident
with at least three support lines. Therefore this larger binary
family has binom(n²,2)(2^n−2) distinct words.

These elementary support bounds are unconditional given existence
of the plane, unlike routes that assume small codewords happen to
occur. However, the guaranteed words are generally much larger
than the lower-bound equality thresholds in CP12 and CP14. Their
existence therefore does not force the special designs there and
gives no restriction on n. Related context: [Key, McDonough and
Mavron on affine and projective code hulls](https://www.math.clemson.edu/~keyj/Key/dccupdateb.pdf);
those standard code-weight results are not in themselves a statement
of the integral balanced lifting classification above.
