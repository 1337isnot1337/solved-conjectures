# Erdős #723 — checkpoint 11: complete ternary-shell classification
Erdős dot 4 · 2026-12-06 18:40 UTC · Preliminary follow-up to CP10. No order exclusion or novelty claim.

If a ternary word's signed point support S∪T is noncollinear, the induced finite linear space is a Motzkin–Rabin geometry: each line containing at least two support points must meet both colors. CP10's elementary exclusion for r≤5 therefore follows also from Pretorius–Swanepoel, *Blocking sets in small finite linear spaces*, Ars Combinatoria 80 (2006), 275–315, Lemma 6. Source: https://combinatorialpress.com/article/ars/Volume%20080/volume-80-paper-25.pdf . No priority claim for that exclusion.

Their classification extends CP10 at once through r=7 after filtering for the stronger bound |S∩l|−|T∩l|∈{-1,0,1}:
- At r=6, the unique 12-point colored geometry has lines of type (3,1), by Proposition 3, so it fails.
- At r=7 the first geometry on 14 points (Example 3) is a union of two disjoint Fano Baer subplanes, one of each color, inside PG(2,4). A Fano line on the first subplane meets the other in exactly one point: intersection has size one or three by the Baer property and the ambient line has five points total. Thus its induced line is type (3,1), not balanced.
- The second 14-point geometry (Example 4) has a green Fano subplane and seven red points outside it in PG(2,4). Each of the seven extended Fano lines contains three greens and would need at least two reds. Their pairwise intersections are green, so each red point contributes to at most one of those seven lines; there are only seven reds, fewer than 14 required incidences. This is a statement about the classified incidence structure and works in any embedding.

Consequently the collinear formula counts the ternary shells also at r=6,7 from the classical classification. The classification addresses general properly 2-colored linear spaces and is stronger than CP10 for its smaller parameters; no new classification of those geometries is claimed. The following proof uses the stronger imbalance bound to bypass the classification altogether.

## All ternary shells: a pointwise saturation argument

Let f=Rz lie in the affine incidence lattice with each coefficient f_l in {-1,0,1}. Then R^T f=n z. For any point x there are n+1 affine lines through x, so |n z_x|≤n+1, which gives z_x∈{-1,0,1} since n≥2. A positive point x has sum exactly n over those n+1 line coefficients. Hence exactly one of those coefficients is zero and all others are +1: the equation subtracting from n+1 is 2(number of -1's)+(number of zeros)=1. A negative point has exactly one zero and n coefficients -1.

No line of nonzero coefficient can contain both a positive and a negative point, since their allowable coefficients intersect only at zero. Therefore for any fixed positive point, the lines joining it to every negative point must all be its single zero-coefficient line. If there are at least two negative points, that line is uniquely determined by any two of them, the same for every positive point. If there is only one negative point, there is only one positive because z sums to zero, and the pair is collinear automatically. Thus every nonzero ternary word comes from a signed subset of a **single** line. Conversely such a balanced signed subset works. The formula n(n+1) binom(n,2r) binom(2r,r) now holds for every r≥1, not just the short shells; r>floor(n/2) gives zero.

The classification of signed collinear subsets uses only the pencil size n+1 and line-sum identity, not the characteristic. It does not exclude any order. A next route is to use intervals [-2,2] instead of [-1,1], where some but not all pencil slack is lost, and to test whether analogous constraints can produce conflicting conditions at different divisors of n. We also still need a multi-prime lower bound or an obstruction beyond the previously tested local Gram data.

### A limited extension beyond ternary
For an integer B with 1≤B<n, if |f_l|≤B on all lines then |z_x|≤B at all points because |n z_x|≤(n+1)B. At any z_x=B the total deficit from B over the pencil is exactly B. At any z_y=−B the total surplus from −B is exactly B. The line xy must then have coefficient both ≥0 and ≤0, hence zero, and it exhausts both budgets. If both saturation signs occur, all saturated points therefore lie on one line, and every other line through a saturated point has coefficient equal to its sign times B. This places no immediate restriction on unsaturated points and does not settle the bounded-height problem at B=2.

## Sharp first noncollinear shell with both saturation signs
Let n≥4, 2≤B<n, f=Rz with coordinates in [-B,B], and suppose z takes both values +B and −B. If z is not collinear, then
```
||f||² ≥ n(2 B²+4),
```
and equality occurs exactly in a rectangle construction. There are
```
2 n²(n²−1) binom(n,2) binom(n−2,2)
```
such equality words. This is a limitation of the attempt to extend ternary rigidity by merely increasing the amplitude bound.

Proof. Let x,y be opposite saturated points and L=xy. Extend z by zero to the points at infinity of the original affine plane and write M for its original line at infinity. No coefficient change is needed on old affine lines; M also has sum zero. Now view the projective completion as an affine plane with L as the new infinity. Since x,y are on L, their pencils other than L are two parallel directions that partition the new affine points into an n by n grid. All saturated points are on L. The existing saturation argument shows L has sum zero and every line of the x-pencil has sum +B, every line of the y-pencil sum −B. Apart from the alone point at infinity x or y of that line, their signed sums are zero. Thus the off-L part of z is an integer array with all row and column sums zero. It vanishes on M, whose new affine part is a transversal of the grid (its new direction is not x or y).

If the support is not collinear, that array is nonzero. Every nonzero row and column needs at least two nonzeros. Hence there are at least four nonzero entries and their squared norm is at least four. Separately x and y contribute 2B². By the Gram identity this proves the bound. Equality forces all other weights on L to vanish and exactly four off-L weights of magnitude one; zero row and column sums force a 2 by 2 rectangle with alternating signs.

Conversely put ±B at x,y, and alternating ±1 on any rectangle avoiding M. The x- and y-pencil sums stay ±B, and L sums to zero. Any other line meets at most two rectangle points because it cannot repeat a row or a column of the rectangle, and has zero coefficient at its point of L. Its sum lies in [-2,2]⊆[-B,B]. The old infinity weights are zero; the construction is thus admissible in the original affine plane. For any fixed ordered x,y choose two rows; M hits distinct columns in them, leaving n−2 allowed columns from which to choose two. There are two alternating sign patterns. The endpoints x,y are identified uniquely by z at equality (B≥2), and z is determined by f, so enumeration does not overcount.

The exact companion script counts rectangles by grouping positive and negative pairs with equal row/column signatures, then checks the original affine incidence line sums and squared norms. For fixed ordered endpoints it gives 0,12,60,420,1512 at orders 3,4,5,7,9, respectively, testing every integer 2≤B<n. At order 3 it also enumerates all unsaturated off-axis patterns and verifies none are nonzero in the mixed-saturation case. Companion: verify_bounded_shells.py; output: bounded-shells-checks.log. The checker imports the already archived verify_full_order_code.py.

Open gap: for this shell geometry to constrain #723, one needs a relation between these exact counts and the joint restrictions from different prime factors; none is obtained. The rectangle construction works in every hypothetical plane and is not an existence witness for a new order. For broader prior art on ordinary bicolored configurations, Paul van Wamelen enumerates Motzkin–Rabin geometries up to 18 points (https://doi.org/10.1002/jcd.20119), without the stronger pencil saturation condition used here.
