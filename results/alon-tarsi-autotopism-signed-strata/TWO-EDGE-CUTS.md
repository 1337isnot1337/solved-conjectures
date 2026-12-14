# Alon–Tarsi conjecture: exact two-edge-cut lift rules for cyclic quotients

**Restricted quotient result**, supplementing [signed strata and quotient counts](PROOF.md). This does not prove any new unrestricted nonvanishing assertion. Direct written audit only; no independent review, formal verification, or priority claim.

## Translation-color formulation

Let $`G`$ be a finite abelian group of order $`d`$. One quotient color graph is a $`d`$-regular bipartite multigraph, every edge oriented left to right, with a shift $`a_e\in G`$. A lift chooses a left label $`x_e`$ and right label $`y_e`$ with $`x_e-y_e=a_e`$, such that each vertex sees the whole group exactly once. Denote the number of lifts by $`N`$. Cyclic quotients use $`G=\mathbb Z/d\mathbb Z`$; the cut lemma is valid also for noncyclic finite abelian groups. Each connected component must have shift sum zero: the two shores have equal cardinality by regularity, and summing the left labels and subtracting the right labels therefore gives zero. This total-balance condition alone is not sufficient.

## Exact balanced two-edge-cut reduction

Suppose a vertex cut separates two nonempty shores $`S,T`$ with exactly two crossing edges, one $`e`$ from left in $`S`$ to right in $`T`$, the other $`f`$ from left in $`T`$ to right in $`S`$. In each shore replace the two dangling incidences by one edge from its left endpoint to its right endpoint. Set the new shift on shore $`U`$ equal to minus the sum of all shifts on edges with both endpoints in $`U`$. Denote the resulting two lifted-color problems by subscripts $`S,T`$. If the original shift sum is nonzero there is no lift. If the original shift sum is zero, then exactly

```math
N=\frac{N_S N_T}{d}.
```


To prove this, note that each shore has equal numbers of left and right vertices, since regularity and one crossing incidence on each side cancel in the degree sum. Given a lift of the original graph, let $`x,y`$ be the colors at the left and right dangling endpoints of $`S`$, and $`x',y'`$ those of $`T`$. Summing over internal edges in $`S`$ gives $`y-x`$, as the full group sums cancel except for the two dangling incidences. Thus the virtual shift of $`S`$ is exactly $`x-y`$; the other is $`x'-y'`$. The operation is reversible once the dangling endpoint colors satisfy the original constraints. For any lift on $`S`$ and any lift on $`T`$, uniformly translate all colors on $`T`$ to achieve $`x-y'=a_e`$. There is a unique translation in $`G`$. The other equation $`x'-y=a_f`$ then follows from zero total and the fact that the virtual shifts sum to $`a_e+a_f`$. Translation preserves all vertex conditions and has no stabilizer because there are labeled edges on $`T`$ after completing the cut. Thus for each fixed lift on $`S`$ exactly $`N_T/d`$ distinct lifts on $`T`$ match it. This proves the counting identity even when some factors have no lift.

Every balanced two-edge cut can therefore be removed independently, with one factor of $`d`$ in the denominator per split. When all terminal pieces are two-vertex bundles of $`d`$ parallel edges, zero sum is sufficient by [Marshall Hall’s prescribed-differences theorem](https://doi.org/10.1090/S0002-9939-1952-0050579-7), applied to the individual bundle shifts. Each completed piece has zero sum by construction; the original component is assumed balanced. This supplies an actual sufficiency class and an exact reduction of counts to the terminal bundles, not a claim that all skeletons are made of such pieces. If no bond orientation is specified, it is automatic that a two-edge cut in a $`d`$-regular bipartite graph has one crossing incidence each way when $`d\ge3`$, since $`d`$ times the difference of the shore's left and right sizes is the difference of its two crossing counts.

## Obstruction beyond the cut rule

Take $`G=\mathbb F_3`$ and color graph $`K_{3,3}`$ with shift $`a_{ij}=ij`$, for row and column indices $`i,j\in\mathbb F_3`$. The total shift is zero. There is no two-edge cut, and there is no lift. Indeed every permutation of $`\mathbb F_3`$ in row $`i`$ is affine, so $`x_{ij}=s_i j+t_i`$ with $`s_i\ne0`$. The right colors are $`(s_i-i)j+t_i`$. If two of these three affine functions have different slopes, they agree at one $`j`$, contradicting distinctness of the right colors in that column. Therefore $`s_i-i`$ is constant across all $`i`$, forcing some $`s_i=0`$. This is a structural obstruction to replacing the lift problem by global label balance alone; it is not a counterexample to Alon–Tarsi or a finite-order conjecture target.

## Attribution and scope

The quotient condition is the additive cyclic form of delay/distortion edge coloring; see [Agelos Georgakopoulos, Delay Colourings of Cubic Graphs](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v20i3p45) for a different palette-size guarantee. Hall's theorem is the earlier two-vertex input. The cut rule performs the count without assigning any sign to uncounted Latin-square strata. For even cyclic order in the companion proof all actual fixed-stratum lifts have the same sign; the generalized group statement here is a constraint-counting theorem, not an additional sign claim. Audit: shifts are left minus right, virtual edges may have arbitrary labels, and any count factor is divided only by a free action on a nonempty completed shore.
