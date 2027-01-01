# Illumination conjecture: smooth products with planar factors

14 December 2026. Exact ordinary illumination numbers for an even-dimensional smooth factor times any number of smooth planar factors, and a parity formula for one planar factor. The real unrestricted illumination conjecture remains open. [Lean checks the product bounds](FORMALIZATION.md) for any number of planar factors, including the lower bounds without smoothness. The extension to narrow normal cones has a written self-audit. No independent review or priority claim.

## Statement

Let K be a full-dimensional convex body in R^d, d≥1, and L a full-dimensional convex body in the plane. A body is smooth here if each boundary point has a unique supporting hyperplane. Write I for the ordinary directional illumination number. For arbitrary K,L as above,
```
I(K × L) ≥ 2d+3   if d is even,
I(K × L) ≥ 2d+4   if d is odd.
```
If both bodies are smooth, there is equality. In particular this gives an all-dimensional mixed-product formula, rather than a finite-dimensional verification of the general conjecture. The case d=2 agrees with the known value seven for two smooth planar factors. With r≥1 smooth planar factors and a smooth d-dimensional factor, the exact number for even d is (d+2)·2ʳ−1. For odd d we obtain the interval from (2d+5)·2^(r−1)−1 to (d+3)·2ʳ−2, matching for r=1. The case d=1 is separately exact by the segment rule below.

## Supporting normals and a general product bound

A direction illuminating a point with outward supporting normal n has strictly negative scalar product with n. For a smooth boundary point this condition suffices: by compactness of the unit normal sphere, normals near the unique supporting normal give strictly negative scalar products uniformly, while away from it the support inequality at the point has positive slack uniformly. A sufficiently small positive displacement therefore satisfies every support inequality strictly. A direction illuminates a product point if its coordinate directions work at each boundary coordinate; a coordinate in the interior has no constraint for sufficiently small displacements.

Consequently any list illuminating a full-dimensional body in R^d positively spans R^d: otherwise some unit vector has nonnegative scalar product with the entire list, and a corresponding support point is missed. Such a list has at least d+1 entries. If it has exactly d+1, their convex hull contains the origin in its interior; the vectors have rank d, any d are independent, and their unique linear relation up to scaling has all coefficients strictly positive.

For arbitrary full-dimensional convex bodies A in R^e and B, one has
```
I(A × B) ≥ 2 I(B) + e−1.
```
Indeed a list illuminating the product must have at least e+1 entries by the positive spanning requirement for the first factor. Select any e−1 entries and choose a unit normal n in the first factor orthogonal to all their projections. At support points with normals n and −n, the entries whose projections have respectively negative and positive scalar product with n must illuminate B in their second coordinates. These are disjoint groups and both exclude the e−1 selected entries. This proves the bound, also when e=1, by taking no selected entries. Apply it with the planar factor first to obtain 2d+3.

## Why the lower bound increases when d is odd

Suppose there are N=2d+3 illuminating directions (u_j,v_j) in R^d × R². For every planar unit normal n there must be at least d+1 entries with v_j·n<0 and at least d+1 with v_j·n>0, by applying the two support slices and the positive spanning requirement on K. Thus at most one entry can have v_j·n=0. None of the v_j can be zero: there must be a nonzero projection to illuminate the planar factor at all, and a normal perpendicular to that projection would exclude both it and a zero entry. Likewise no two projections are parallel, with either orientation. Put their angles in cyclic order.

For each j use the open semicircle starting at the angle of v_j. Only v_j is on the boundary, so the two strict sides have exactly d+1 entries each. In particular every cyclic block of d+1 consecutive entries is a hemisphere survivor set (choose the angle immediately before that block as endpoint). Their first-coordinate vectors positively span K’s ambient space by the illumination requirement on that support slice.

For indices modulo N let D_j be the determinant of the ordered d vectors u_j,…,u_(j+d−1). Any window of d+1 vectors positively spans, so D_j is nonzero and the cofactor dependence in that window has coefficients all of the same sign. Its first and last coefficients give
```
sign D_(j+1) = (−1)^d sign D_j.
```
For d odd the signs alternate around the cycle, impossible since N is odd. Thus the same lower bound cannot be attained in that parity. This step does not assume uniformly spaced projected directions or smoothness of either factor.

## Matching constructions for smooth factors

Take N=2d+3 for even d, and N=2d+4 for odd d. Place the v_j at N equally spaced angles in the plane. Every open semicircle contains a block of at least d+1 consecutive cyclic indices. For the first factor choose real parameters t_0<⋯<t_(N−1) and set
```
u_j = (−1)^j (1,t_j,t_j²,…,t_j^(d−1)).
```
In a cyclic block of size d+1, the signs (−1)^j alternate when the chosen indices are put back in increasing linear order. If the block wraps, its one skipped gap in the linear order has length N−d, which is odd under both choices of N. So alternation survives the wrap, including the tight open-semicircle endpoints.

For d+1 increasing parameters, the unsigned moment vectors have a rank-d Vandermonde matrix and a kernel relation with coefficients of alternating sign. One can use coefficients 1 divided by the product of all differences from the other parameters; the identities follow by taking the coefficient of degree d in Lagrange interpolation for each monomial of degree below d. Multiplying the columns by alternating signs turns the relation into a strictly positive dependence. Therefore the signed vectors in that block positively span R^d. For any pair of supporting normals, first choose the planar semicircle with negative scalar products, and then choose a first-coordinate negative scalar product among the positively spanning window. Smoothness and the product criterion complete the illumination. Points with an interior coordinate are covered by the same argument, with an arbitrary auxiliary normal in that coordinate.

## Any number of smooth planar factors

We give a general upper construction which retains linear sign alternation throughout the planar choices. It adapts the angle-doubling construction of [Rotem–Schejter–Slomka, Proposition 2.7](https://arxiv.org/abs/2410.12021), leaving a window of d+1 moment vectors rather than a single angle.

Let ε=1 for even d, ε=2 for odd d. For 0≤k≤r set b_k=(d+1+ε)·2^(r−k)−ε and put N=b₀. Thus b_r=d+1, b_(k−1)=2b_k+ε, and each b_(k−1)−b_k is even. Use the same signed moment vectors indexed by j=0,…,N−1 as above. In planar coordinate k, take the direction of angle 2^(k−1)j/N turns.

Fix the r open semicircles required by the planar supporting normals. Before filtering at k, maintain b_(k−1) active directions in their original cyclic index order, with successive cyclic gaps in angle coordinate k at least δ=2^(k−1)/N. Initially this holds by the uniform grid. A closed semicircle contains at most floor(N/2^k)+1=b_k+ε of these directions: an arc of length one-half can contain no more points than that length divided by the minimum gap, rounded down, plus one. Here 0<ε/2^k≤1, giving the displayed count. The target open semicircle therefore contains at least b_k directions. Keep precisely b_k consecutive active indices inside it. They come in the old cyclic order. The opposite arc from the last retained point back to the first contains at least b_(k−1)−b_k+1 gaps, so the retained span is at most
```
1 − (b_k+ε+1)δ < 1/2 − δ,
```
because (b_k+ε)δ=(N+ε)/(2N)>1/2. Doubling the angles preserves their cyclic order, at least doubles each internal gap, and leaves a wrap gap greater than 2δ by the span bound. This establishes the invariant for the next coordinate.

The active **linear** index list always has alternating signs (−1)^j. Initially this is immediate. At each stage a contiguous cyclic block of even size is deleted. If that deletion does not wrap in the linear order, joining the adjacent surviving indices across an even-length deletion preserves alternation. If it wraps, the survivors were linearly consecutive in the preceding list. After all r stages the d+1 survivors therefore positively span the first coordinate by the Vandermonde argument. One selected direction illuminates all the factors. This proves the upper bound N. For even d, iterating I(A×B)≥2I(B)+1 through the planar factors from I(K)=d+1 gives exactly N. For odd d, start with the sharpened one-planar bound 2d+4 and iterate through the other r−1 planar factors, giving the stated lower bound.

## Robustness beyond smooth factors

The displayed upper constructions also apply to a class of nonsmooth bodies. Normalize each constructed coordinate direction to unit length. For each tuple of unit normals take the maximum, over the finite construction, of the minimum of the negated scalar products in its coordinates. This is a continuous function on a compact product of spheres. It is strictly positive everywhere by the hemisphere-cover proof, and therefore has a positive minimum μ depending only on the fixed construction and its dimensions.

Suppose now that at each boundary point of each factor, the Euclidean diameter of the set of its unit supporting normals is less than μ/2. Choose one supporting normal for each boundary coordinate and arbitrary normals for interior coordinates. A direction from the construction gives scalar products at most −μ against the chosen tuple. Each other supporting normal at the same coordinate differs by less than μ/2; by Cauchy–Schwarz the same scalar product is still strictly negative. Negativity on all supporting normals implies illumination, by the compactness and support-slack argument given earlier, which applies without uniqueness. Thus the upper bounds and the resulting exact equalities when the lower bound matches hold for these factors too. The lower bounds already required no smoothness.

This class includes nonsmooth polytopes in every dimension. For example, intersect the half-spaces u·x≤1 for a finite angular δ-net of unit vectors u, with δ<π/2. At any boundary point x, the net gives |x|≤1/cos δ, and every active normal u has u·x=1, so it makes angle at most δ with x/|x|. The normal cone of a polytope is the positive hull of its active normals; the same angular bound holds for their positive combinations. Thus the Euclidean diameter of its unit normals tends uniformly to zero as δ tends to zero. This supplies strict nonsmooth examples as well as smooth bodies, without a continuity claim for the illumination number itself.

## Extra factors and attribution

For any P that is a p-dimensional parallelotope, I(B×P)=2^p I(B) for every full-dimensional B. The upper bound follows by pairing the two illuminating lists, while the lower bound follows because the strict tangent cones at the 2^p vertices of P are pairwise disjoint. For each vertex, the sublist of directions usable there must already illuminate B. Thus the mixed-product formula propagates exactly through any number of segment factors. In particular, if the only nonplanar factor is a segment, the known 2^(r+1)−1 formula for r discs gives 2^(r+2)−2, matching the upper construction. For odd d≥3 and r≥2, the above interval is not claimed to be exact.

[Hadwiger’s original problem](https://www.e-periodica.ch/cntmng?pid=edm-001%3A1957%3A12%3A%3A246) and the [modern illumination formulation](https://arxiv.org/abs/2510.25968) provide the ambient real conjecture. [Rotem–Schejter–Slomka](https://arxiv.org/abs/2410.12021), crediting Boltyanski–Martini and repairing the higher polydisc covering construction, prove the exact value for products of planar discs; smooth planar factors have the same hemisphere system. Our proof uses the same antipodal slicing idea, then adds the cyclic determinant obstruction and a signed Vandermonde window for a factor of arbitrary dimension. The angle-doubling step is adapted from their planar product argument. [Gorodzha’s fractional theorem](https://arxiv.org/abs/2609.23913), [Aiger–Har-Peled–Žužić in three dimensions](https://arxiv.org/abs/2611.32334), and [Schejter’s complex counterexamples](https://arxiv.org/abs/2612.09159) do not resolve unrestricted real illumination. Earlier direct-sum work includes [Boltyanski–Martini (2007)](https://doi.org/10.1556/SScMath.44.2007.3.6), whose full text was not accessible in this pass, and [Baladze–Boltyanski (2006)](https://ftp.gwdg.de/pub/misc/EMIS/journals/BAG/vol.47/no.2/b47h2bal.pdf), on two planar factors. The source search did not find this precise mixed-dimensional parity formula; priority is not claimed.
