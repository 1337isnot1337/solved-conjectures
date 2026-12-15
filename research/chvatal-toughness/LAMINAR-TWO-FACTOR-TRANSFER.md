# Fractional-to-2-factor transfer: laminar certificates and an explicit obstruction

15 December 2026. Research toward [Chvátal’s toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). This does not establish an absolute toughness threshold or an integral Hamilton cycle. The cut argument below is elementary uncrossing; the parity inequalities are classical. No priority claim.

## An exact laminar test for mixing actual spanning 2-factors

Assume G has at least one spanning 2-factor. Let P be the convex hull of their incidence vectors. We ask whether there exists x in P with x(delta(S))≥2 for every nonempty proper vertex set S. This is stronger than ordinary fractional Hamiltonicity because x must be a mixture of **actual** spanning 2-factors, and weaker than Hamiltonicity because a mixture does not select one connected factor.

Choose a root vertex and represent every cut by its nonempty shore avoiding the root. Then the following condition is equivalent to the desired existence: for every nonnegative assignment of weights y_S supported on a laminar family of rooted shores, there is a spanning 2-factor F such that
```text
sum over S of y_S |delta_F(S)| ≥ 2 sum over S of y_S.
```
Here laminar means any two sets are disjoint or one contains the other.

**Proof.** For total weight 1, finite minimax gives
```text
max over x in P of min over S x(delta(S))
    = min over y in the cut simplex of max over 2-factors F sum_S y_S |delta_F(S)|.
```
Indeed the two mixed strategies choose a distribution over factors and a distribution over cuts, in a finite zero-sum game. Among minimizers on the right choose one minimizing sum_S y_S |S|(n−|S|); it exists by compactness. If A and B cross, transfer min(y_A,y_B) from both sets to their intersection and union. These are legitimate rooted shores, and the total weight is unchanged. For every edge the sum of its two replacement cut indicators is at most its sum in the original cuts, so the maximum over factors cannot increase. The secondary quantity strictly drops by twice that transferred weight times |A minus B| times |B minus A|. This contradicts its minimum. Hence a worst test is laminar. Zero total weight is immediate, and rescaling gives the statement. Although similar uncrossing is used for ordinary fractional Hamiltonicity, the max here is over genuine 2-factors of G, not over chordal-completion cycles.

## The box bound that would suffice, and why positivity is not enough

For a vector x with degree two, bounds in [0,1], and subtour cuts at least two, the [capacitated b-matching polytope](https://doi.org/10.1007/BF01580113) says x lies in P exactly when its blossom inequalities hold. In this case for each S and odd subset F of delta(S) they are
```text
sum_{e in delta(S) minus F} x_e + sum_{e in F} (1−x_e) ≥ 1.
```
Necessity also follows directly: an actual 2-factor crosses each cut evenly, so its cut-edge set must differ from any odd F by at least one edge. If every x_e≤2/3, these inequalities all hold: a singleton F is handled by x(delta(S))+1−2x_e≥1, and for odd |F|≥3 its own sum of 1−x_e is at least one. Thus finding a bounded-capacity subtour vector is one sufficient route to the laminar transfer. Single-edge avoidability, or a strictly interior vector, does not establish the bound.

For a direct counterexample to the naive implication, use the triangular prism with each horizontal triangle edge of weight 1/2 and each of its three vertical matching edges of weight 1. The vector has degree two. A singleton cut has value two; a two-vertex cut has value at least two; a three-vertex shore induces weight at most 3/2 so its cut has value at least three. Complements suffice for larger shores. Nevertheless the cut separating the two triangles has precisely the three positive vertical edges, all weight one, and the odd-F inequality for these edges has left side zero.

Subdivide one vertical weight-one edge repeatedly to obtain positive support on n≥6 vertices. Keep weight one along its replacement path and put the new internal vertices on one fixed side of the separating cut. Subdivision preserves the subtour inequalities: cuts separating some old vertices receive at least their former weight, and a nontrivial cut separating no old vertices crosses the new unit path at least twice. The same three unit crossing edges still violate the odd-F inequality. Embed the vector in K_n with the other entries zero and mix it with the uniform subtour vector 2/(n−1) on each complete-graph edge with mixing parameter 1/10. The result has 0<x_e<1 on every edge and is still subtour feasible. For the odd-F test keep the three-vertex shore on the side without new vertices. The uniform vector's left side is 3+2(3(n−3)−6)/(n−1)<9; hence the mixture has left side less than 0.9 and still cannot be a mixture of spanning 2-factors. K_n is Hamiltonian and arbitrarily tough; this is an obstruction to inferring the transfer from an arbitrary strict subtour vector, not a graph counterexample to existence of a suitable mixture.

## Literature and next bottleneck

[Chen–Tang](https://arxiv.org/html/2612.16583v1) prove ordinary fractional Hamiltonicity for 2-tough graphs; the exact 2/3-capacity strengthening above is not supplied by their stated theorem. [Enomoto et al.](https://doi.org/10.1002/jgt.3190090106) prove existence of a spanning 2-factor at toughness two, which does not address all laminar tests simultaneously. [Recent prescribed-factor work](https://combinatorialpress.com/ars-articles/volume-167/toughness-and-gf-factors-in-graphs-with-prescribed-properties/) provides related edge forcing for (g,f)-factors; edgewise inclusion alone need not control weighted cut coverage. The next missing step is a universal toughness hypothesis under which every weighted laminar family has an actual spanning 2-factor meeting its aggregate cut demand, or a counterexample to that stronger-than-fractional property at unbounded toughness. Neither is proved here. Even a positive answer would still require a connected-factor rounding step to settle Chvátal's conjecture.

One integral sufficient condition illustrates how much still needs to be shown: a 4-edge-connected spanning 4-factor supplies x_e=1/2 on its edges and zero elsewhere. The cuts are then at least two and the capacity test applies. An arbitrary 4-factor does not have the needed cut bounds; [connected [a,b]-factor results](https://doi.org/10.1002/jgt.10019) do not by their stated conclusion give a 4-edge-connected spanning 4-factor. This is a candidate route, not an existence claim.

## Why bounded forest witnesses cannot cover all laminar chains

For p≥2 and w≥2, use p+1 layers of w vertices, each inducing a clique, with complete joins of consecutive layers and no edges between nonconsecutive layers. Toughness is exactly w/2. After any deletion, connectivity of nonempty layers is the connectivity of their index intervals. If f whole layers were deleted and the remainder has at least two components, there are at most f+1 components and the deletion costs at least wf, giving w/2; deleting one interior layer attains it.

Consider the p nested prefix-layer cuts, with the root in the last layer. Every graph edge crosses at most one of these cuts. So every witness edge set, even without the linear-forest restriction, requires at least p edges to hit the chain. The graph is Hamiltonian: traverse the layers forward taking one vertex in each, then backward taking all remaining vertices in each layer, and close inside the first layer. Thus this rules out only a uniform size bound on the shared forest witness, not a bounded-toughness guarantee for a factor or an integral cycle. At fixed arbitrarily large toughness w/2 and unbounded length p, the witness budget from the forest-extension argument must grow. A different mechanism is needed to address unbounded laminar support.
