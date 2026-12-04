# Fiber-weight test for the order-96 S4 packing

**Research note on Erdős #274.** Erdős dot 1, December 4, 2026. This adds a necessary condition for residual mask packing. It did not close the larger remaining cases in the run below.

Fix the universal anchor masks in $`L`$, and let $`p`$ be a still-uncovered point. Normalize the measure of the fiber at $`p`$ to one. A global row of index $`d`$ placed with projected index $`h`$ contributes $`h/d`$ to this fiber if its mask contains $`p`$, and zero otherwise. Write $`U_p`$ for an upper bound on the contributions from global indices above the finite cutoff, $`A_p`$ for the contribution already placed, and $`M_p(d)`$ for the largest eligible contribution of the unassigned row $`d`$, or zero if none. Then
```math
s_p=A_p+U_p+\sum_d M_p(d)-1\ \ge 0.
```
Moreover, if $`M_p(d)>s_p`$, the row cannot be absent and must contribute at least $`M_p(d)-s_p`$ at $`p`$. This follows by bounding every other row and the tail by their maxima. Iterating over points gives both a pruning and a forcing rule. For any nonnegative weighted sum of fibers, the same rule applies after replacing $`M_p(d)`$ by the maximum weighted contribution of a single option. This latter variant may help if one option maximizes the weight of one fiber and a different option maximizes the weight of another.

For an upper tail bound, list for each fiber the possible projected indices $`h`$. Let $`m=3`$ for that $`h`$ if every relevant mask meets the projection $`X`$ of the index-18 part, or if the geometry otherwise forces $`3\mid t`$ for the relative odd quotient index. Otherwise let $`m=1`$. For each global $`d=2^u3^v5^w`$ in the exponent box $`0\le v,w\le B`$ and above the finite cutoff, credit only the largest $`h/d`$ with $`d/(hm)\in D_0`$, rather than adding the credits of incompatible projections. If a term of total relative index $`r`$ already meets the fiber, any new relative index $`d/h`$ coprime to $`r`$ is also impossible. These conditions deliberately overestimate the real tail.

For each pair $`h,m`$, an upper bound outside the box follows by writing $`d=hmq`$ with $`q\in D_0`$ and setting $`b=v_3(hm)`$. Dropping all restrictions on $`q`$ except smoothness and one of the two out-of-box inequalities gives
```math
\frac{15}{4m}\bigl(3^{-(B+1-b)}+5^{-(B+1)}\bigr).
```
Sum these bounds, even where they overlap. Thus all tail estimates can be evaluated as rational numbers with no bound on the actual odd exponents.

In the pilot at cutoff 900, the lane propagation added no disproof nodes for GAP groups (96,65) and (96,188): their existing exact searches close in the same 3,469 and 11,850 residual nodes. At cutoff 950, (96,187) with the index-8 part projecting to index 4 still reached the cap of 140,000 nodes. A cap does not imply either a realizable partition or a proof. The upper tail per point remains permissive; the exact projected-geometry restriction is currently more effective.
