# Splits on at most three consecutive terminals: an arbitrary-size PSD case

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This strengthens the [winding-one criterion](split-circulation-criterion.md) for local splits.

**Proposition.** Suppose every circular resistance split of a matching on $`m\ge3`$ cables is represented by at most three consecutive terminals. For even $`m`$, the signed stress is PSD for all ordered directions and all positive cable multipliers. For odd $`m`$ the same conclusion holds if the cyclic angular gaps $`\alpha_i=\theta_{i+1}-\theta_i`$, with $`\theta_m=\theta_0+\pi`$, satisfy
```math
 \prod_i \sin(\alpha_i+\alpha_{i+1})
       \ \le\ 2^m\prod_i \sin\alpha_i .
```
In particular, there is no hypothesis of equal cable multipliers or rotational response symmetry for equally spaced directions.

Use the angular circulation of the winding-one criterion. Write $`S_i^\flat`$ for flux on the arc $`i\to i+1`$ (one gap) and $`L_i^\flat`$ for flux on $`i\to i+2`$ (two gaps), with indices modulo $`m`$. The total flux across each elementary gap is the same number $`F`$ by conservation. If $`F=0`$, there are no nonzero nonsingleton contributions, so PSD follows. Otherwise
```math
 F=S_i^\flat+L_i^\flat+L_{i-1}^\flat,\qquad
 z_i=L_i^\flat/F\ge0,\qquad z_i+z_{i-1}\le1 .
```
Realizing the circulation as a nonnegative sum of winding-one cycles is equivalent to realizing $`z`$ as the vector of marginal probabilities of disjoint dominoes on the circular list of gaps: a domino beginning at gap $`i`$ covers gaps $`i,i+1`$; fill all uncovered gaps by monomers. Each resulting tiling goes around once, and the monomer marginals necessarily match $`S_i^\flat/F`$.

For even $`m`$, the polytope $`z\ge0,\ z_i+z_{i-1}\le1`$ has only integral vertices. For odd $`m`$ its only nonintegral vertex is $`z_i=1/2`$ for all $`i`$; cutting by $`\sum_i z_i\le(m-1)/2`$ gives exactly the convex hull of disjoint domino patterns. Here is a direct verification. If a feasible point has a fractional coordinate, consider components of fractional coordinates joined by tight adjacent sums. If any such component is a path (including an isolated coordinate), perturb its entries alternately by a sufficiently small amount of either sign. No tight adjacent sum joins a fractional coordinate to an integral one; other relevant inequalities have slack. This contradicts extremality. The only remaining case is every adjacent sum tight. On an even cycle one can still perturb alternately; on an odd cycle this forces the half vector. Its $`m`$ tight rows are independent, so each incident edge is obtained by releasing one tight sum and keeping all the others. Along that edge the coordinates move alternately from $`1/2`$ by $`+t,-t`$, with both ends at the released sum decreasing. Thus the total decreases from $`m/2`$ by $`t`$, and the cut first meets the edge at $`t=1/2`$, where all coordinates are integral. A new vertex upon cutting a polytope by one halfspace can only arise along a cut edge: a point in the relative interior of a face of dimension at least two still admits a nonzero perturbation in the cutting hyperplane. This proves the domino assertions.

It remains to verify the odd inequality. Suppose $`\sum L_i^\flat>(m-1)F/2`$. For any $`i`$, leave the single index $`i+1`$ out and group the other $`m-1`$ indices into consecutive pairs along the remaining path, with $`(i-1,i)`$ as the last pair. Every pair sums to at most $`F`$, and the last pair sums to $`F-S_i^\flat`$. Thus $`L_{i+1}^\flat>S_i^\flat`$ for each $`i`$, and $`\prod L_i^\flat>\prod S_i^\flat`$. In particular every length-three split weight $`w_i`$ starting at $`i`$ is positive, because it is the only interval contributing to the arc $`i\to i+2`$.

But length-three intervals starting at $`i-1`$ and $`i`$ both contribute to the one-gap arc $`i\to i+1`$. With positive cable multipliers $`\mu_i`$, the formulas are
```math
 L_i^\flat=w_i\mu_i\mu_{i+2}\sin(\alpha_i+\alpha_{i+1}),\qquad
 S_i^\flat\ge(w_i+w_{i-1})\mu_i\mu_{i+1}\sin\alpha_i .
```
The products of multiplier factors cancel in the ratio. The product $`\prod_i(w_i+w_{i-1})`$ is at least $`2^m\prod_i w_i`$ by AM–GM, so the asserted angular condition gives $`\prod S_i^\flat\ge\prod L_i^\flat`$, a contradiction. For equally spaced directions the condition follows from $`\sin(2\pi/m)=2\sin(\pi/m)\cos(\pi/m)`$. Thus in these cases the winding-one decomposition exists and proves PSD through the antiperiodic energy argument.

The even case does not require this angular product argument. Long splits, and odd irregular angle tuples outside the product condition, are not covered here.
