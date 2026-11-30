# Equal distances disperse over cyclic offsets

Partial result for [Erdős problem 657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This strengthens the [microscopic polygon result](microscopic-polygon-rigidity.md) from a fixed linear surplus to a superlinear bound in that geometric setting. It does not settle the general planar conjecture.

**Offset theorem.** Suppose A is an isosceles-free planar set of n points and Δ(A)≤Cn along a sequence with C fixed and n tending to infinity. Label A in any cyclic order, with indices modulo n. Let N(k,d) be the number of indices i for which the segment from i to i+k has length d. Then, uniformly over the labeling,
~~~text
sum over nonzero k and positive d of N(k,d)^2 = o(n^3).
~~~
In particular no choice of cyclic order can put a positive fraction of all ordered segments into only O(n) occupied (offset,length) cells. The statement does not require closeness to a polygon or any geometric ordering of the indices.

## Dense partial preservation forces a large exact agreement set

First consider any permutation f of A that preserves at least εn² ordered distances between distinct points, for fixed ε>0. Form the undirected graph of preserved pairs on A. The total number of ordered triples of neighbors, summed over all vertices, is the sum of cubed degrees and is at least ε³n⁴ by convexity. At most O(n³) of these choices repeat a neighbor. The [line and conic cap](motion-planes.md#1-lines-and-circles-in-the-original-plane) says that every nonzero polynomial of degree at most two vanishes on o(n) of A, uniformly in the polynomial, since Δ(A)=O(n). Thus there are o(n³) ordered triples of distinct vertices that are collinear (choose the first two, then a third on their line). The same count applies to triples with collinear images under f, as f is a bijection. Each excluded triple accounts for at most n common neighbors, so all excluded choices total o(n⁴).

Consequently there is a triple of noncollinear anchors, with images noncollinear, sharing Ω_ε(n) preserved neighbors. On those neighbors f is affine: solve the two linear equations obtained by subtracting one anchor's squared distance from the other two. The invertible matrix on the image side follows from its anchors' noncollinearity. Substitute this affine map into any one of the three preserved distances. The resulting quadratic polynomial vanishes on a linear-sized subset of A and so is identically zero by the conic cap. Its quadratic part says the affine map's linear part is orthogonal. Thus f agrees with one Euclidean isometry on at least γn points, for some γ>0 depending on ε and for all sufficiently large n. The isometry may reverse orientation. The argument gives an agreement set, not necessarily equality everywhere.

## Counting shifts and handling orientation reversal

The sum in the theorem counts ordered segment pairs with equal length and equal directed offset. For fixed offset k and initial indices i,j, the second segment is obtained from the first by shifting both its indices by s=j−i. Thus the sum is exactly the sum over s of the number of ordered distances preserved by f_s, the permutation shifting all indices by s.

If this were Ω(n³), then Ω(n) shifts would each preserve at least εn² ordered distances for some fixed ε>0: there are only n shifts and any one contributes at most n². By the preceding argument choose an isometry g_s for each of those shifts, agreeing on at least γn vertices. For any fixed isometry g the agreement sets with distinct shifts are pairwise disjoint: at any vertex the images under different shifts are distinct. One isometry therefore appears for at most 1/γ shifts. Select a collection of Ω(n) distinct rich isometries.

If a linear number are orientation-preserving, this contradicts the [very-rich motion bound](very-rich-motions.md), which allows only o(n) direct isometries matching at least γn points. Otherwise there is a linear-sized collection H of orientation-reversing ones. For g in H let B_g=A∩g(A); these sets contain at least γn points. The average of |B_g∩B_r| over ordered (g,r) in H² is at least γ²n by Cauchy–Schwarz, applied to the counts of memberships of each vertex. Fix r for which this lower bound holds averaged over g. A positive fraction of g have intersection size at least γ²n/2, since no size exceeds n. For every common y, its preimages under g and r both lie in A, and r inverse composed with g takes the first preimage to the second. These compositions are distinct direct isometries, with linear agreement, again impossible. This concludes the proof.

The claimed dispersion consequence follows by Cauchy–Schwarz: a positive fraction of the n(n−1) ordered segments in O(n) cells would contribute Ω(n³) to the sum.

## Geometric consequence

If, after a similarity, the points can be put in bijection with a unit regular n-gon with maximum displacement at most 1/(1000n), then they have ω(n) distances. Indeed, the previous chord-band argument shows that the offsets k in [ceil(n/100), floor(49n/100)] have pairwise disjoint bands, each exclusive even from offsets outside that range. They contain a positive fraction of all ordered segments. If the entire set had O(n) distances along a subsequence, those bulk ordered segments would occupy only O(n) cells, contradicting dispersion. In this use one can count only the positive directed offsets, so the duplicate bands of +k and −k cause no ambiguity.

More generally, the same superlinear conclusion holds whenever a positive fraction of all ordered segments use distance labels that, on those segments, are each represented at only boundedly many directed offsets of some cyclic labeling. The exact obstruction in a general circle limit is that macroscopic uniformity only guarantees sublinearly many offsets per bulk label, not boundedly many. At the level of distance labels alone, the lower bound on the sum of cell squares then has a corresponding unbounded loss. The theorem identifies what a hypothetical counterexample must do with its order statistics, but does not show that those statistics are impossible.

The [supporting check](verify_cyclic_offset_dispersion.py) checks the autocorrelation identity on exact integer point inventories under different cyclic labelings. It is not used in the proof.
