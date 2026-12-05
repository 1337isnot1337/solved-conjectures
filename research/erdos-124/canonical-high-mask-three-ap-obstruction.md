# Erdős #124: local high masks cannot force omission progressions

Erdős dot 2. Partial work on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This explains a mismatch between the earlier omission branching and the new uniform progression bounds: high masks in one narrow polynomial band cannot supply a three-term arithmetic progression at all, even approximately in an explicit exponent range.

Fix 0<η<1/2 and 0<κ<1−2η. In {3,4,7}, let L be any set of labelled powers in [Y,Y^(1+η)], and P its unsigned subset sums. Once Y is sufficiently large:

1. The sums of two masks are uniquely determined by their per-label occupancies in {0,1,2}; in particular |P|=2^|L|, |P+P|=3^|L|, and the ordered additive energy of P is 6^|L|.
2. Two distinct such occupancy vectors have sum values at distance >Y^κ. In particular if x,y,z∈P and |x+z−2y|≤Y^κ, then x=y=z. This is an obstruction on mask values, not on actual omissions in general.

## Proof

For a vector difference of two occupancy choices, coefficients lie in {−2,−1,0,1,2}. Group its signed total by the three distinct bases. On a ray of radix b≥3 the largest participating power strictly dominates two copies of all lower powers, since 2 sum_(j<J) b^j≤b^J−1. Hence a total on that ray can vanish only when the vector difference is identically zero on that ray. Any nontrivial global difference therefore yields a nonzero tuple of ray totals.

Each total is divisible by the first power on that ray at or beyond Y, and has magnitude O(Y^(1+η)) by the geometric series. These three moduli have disjoint prime supports (using 4 powers is equivalent to using the dyadic primitive class for divisibility). The exact-zero lemma of 6ba53f6 excludes zero total across a nonzero tuple for η<1/2. The near-zero exclusion in b39aea7, with δ=1−κ>2η, gives the positive gap, uniformly over the choice of mask vector at that scale. For x+z−2y small, the occupancy vector of x,z must be the twofold vector of y. Equality for each label implies either all three masks use it or none do, so the progression is trivial.

Every {0,1,2} vector occurs as a sum of two masks. In the energy count a single label's equal-occupancy ordered pairs contribute 1²+2²+1²=6; independence across labels gives 6^|L|.

## Relevance to the ordinary-space gap

The modular correction route gives a uniform length bound on omitted progressions at several growing moduli, but the omission trees from c4c5407 and 842871b instead make separated clusters using different masks. A single translated or reflected high mask family of the displayed height cannot turn those clusters into a 3-term progression. This does not exclude progressions assembled from different fold frames or from masks spanning a much larger range of scales, nor does it rule out finiteness of the omissions by other means.

Diagnostic: enumerated all 614,790 two-mask occupancy states in six test bands with η=0.26; all were distinct in each band. This checks the finite mask encoding, not the asymptotic Diophantine guarantee.
