# Spectral interfaces for exact BEC packing

**Status:** Structural packing theorem at the exact Bollobás–Eldridge–Catlin degree product. A cut estimate allows larger interfaces than the earlier [sparse-interface transfer](EXPANDING-BLOCKS-SPARSE-INTERFACES.md). Direct written self-audit only; no independent review, Lean, priority claim, or unrestricted resolution.

## Placement boards with small cut density

Take the local [two-hit theorem without clustering](TWO-HIT-PACKING-NO-CLUSTERING.md), allowing the [positive product margin](SEPARATE-EXPANDING-COMPONENTS.md) $`ab\le(1+c_0\gamma^3)n`$ for a sufficiently small absolute $`c_0`$. Let M be the binary matrix of forbidden placements on an additional static board. For suitable constants $`c_1,c_2,\theta>0`$, it suffices that the row and column sums of M are at most $`c_1\gamma^3n`$ and that on every cut with both sizes at least $`\theta\gamma^3n`$ the density of M is at most $`c_2\gamma^2`$. One can take $`\theta`$ to be a sufficiently small constant relative to the surviving minimum-degree constant, then choose $`c_2`$ smaller than the cut reserve constant at that scale.

To verify this, follow the same tentative bijection and omit its invalid entries after local-minimum fixing. For any tested source set of size at most a the forbidden-choice count is at most $`\varepsilon'a`$ with high probability, for $`\varepsilon'=\zeta'\gamma^3`$, if $`c_1`$ is sufficiently small in terms of $`\zeta'`$. Indeed the probability for k selected test rows to hit forbidden entries is at most $`(c_1\gamma^3n/(n-k+1))^k`$; the subset union bound at $`k=\lfloor\varepsilon'a\rfloor+1`$ is exponentially small in k when $`2\mathrm e c_1/\zeta'<1`$. Apply this to every source neighborhood and, by reversing the tentative map, to each target neighborhood with cap b. The same estimate bounds total invalid entries by $`\varepsilon'n`$. Degrees and multiplicities therefore lose only the quantities already charged in the sparse-board proof. Omitted placements increase the eligible target set, and high rows still have enough fixed neighbor images for the two-hit count. The pointwise minimum reserve survives the additional board loss $`c_1\gamma^3 n`$. For the cut test use the actual cut-density bound $`c_2\gamma^2`$ in place of the degree-to-cut estimate. With $`c_2`$ sufficiently small this leaves a positive fraction of the $`\Omega(\gamma^2)`$ candidate-density reserve. The published rotation lemma finishes on the exact allowed board. This argument uses no assumptions on independence of forbidden entries.

## Interface transfer

Use the source partition and local caps $`a_i,b`$ of the earlier separated-block theorem. Let $`n_i`$ be the block order and $`\gamma_i`$ its local parameter. Before packing block i, let $`K_i`$ be the rectangular adjacency matrix from previously packed target vertices to that block. Assume that all between-block degrees are at most t and that

```math
at\le c_1\gamma_i^3 n_i,
\qquad
K_i=p_i J+E_i,\quad ap_i\le c_1\gamma_i^3,\quad
a\|E_i\|\le c_3\gamma_i^5 n_i
```

for every i with a nonempty predecessor set, where $`c_3`$ is sufficiently small. This decomposition is a condition on the target and the processing order and does not depend on the chosen packings.

The actual forbidden-placement matrix for the new block is bounded entrywise by $`B_iP K_i`$, where $`B_i`$ records source edges into previously packed classes and P is the permutation matrix of their assignments. Every forbidden entry has at least one corresponding path in this product. Both maximum row and column sums of the forbidden matrix are at most at by the outer degree cap. Also $`\|B_i\|\le a`$: row and column sums are at most a, and Cauchy–Schwarz gives the square root of their product as a norm bound. The constant part of the product contributes at most $`ap_i|S||T|`$ on any cut. The error is at most $`a\|E_i\|\sqrt{|S||T|}`$, hence its density on the stipulated large cuts is at most $`(c_3/\theta)\gamma_i^2`$. Choose $`c_3`$ accordingly. This fits the generalized board theorem. Pack the classes sequentially, so every cross conflict is checked at its later class. Thus the allowable interface cap now has order $`\gamma_i^3n_i/a`$ rather than $`\gamma_i^6n_i/a`$, under the stated spectral condition.

## Balanced exact examples with larger interfaces

Take even balanced degree caps $`a=b`$ with $`n=ab+a+b`$ and two equal blocks of order $`m=n/2`$. Let t be a sufficiently small fixed multiple of $`b\gamma_i^3`$, rounded down. Prepare each block using the earlier binomial realization, with actual internal maximum degree $`b-t`$. Its two-hit criteria can use cap b: replacing b by $`b-t`$ in the generating edge density changes the expected lower two-hit counts by a factor tending to one, and only lowers upper singleton counts. The proof has fixed relative slack in the lower bounds. The local product margins use the same partition cap $`a_i\sim a/2`$.

Between the blocks, place a t-regular circulant bipartite graph: index each side cyclically modulo m and choose t distinct offsets. Its constant part has density $`p_i=t/m`$. One can choose the offsets with $`\|E_i\|=O(\sqrt{t\log m})`$. Indeed, for the circulant matrix the nonconstant singular values are the magnitudes of the nontrivial Fourier sums of the selected offsets. Uniform sampling without replacement gives mean zero and a tail $`\exp(-\Omega(s^2/t))`$ for deviation s in each real or imaginary part, by a transposition coupling and bounded differences. Union bound over the characters, as in the abelian random Cayley method of [Alon–Roichman](https://doi.org/10.1002/rsa.3240050203). Here $`a\sqrt{t\log m}=o(\gamma_i^5m)`$, so the spectral condition holds. Because every target gains exactly t interface neighbors, the full target has actual maximum degree b. An a-regular source realizes exact balanced BEC equality. The interface degree grows at order $`b/\log^3 n`$ rather than the earlier $`b/\log^6 n`$ range.

## Audit and attribution

The packing step uses Kim–Liu's published rotation and the audited local two-hit method. The forbidden bipartite board is the list-packing model of [Győri–Kostochka–McConvey–Yager](https://doi.org/10.1016/j.disc.2016.03.001), whose maximum-degree and size criteria have different hypotheses; no novelty is claimed for the list-packing formulation. The new ingredients are separate degree and cut budgets for a placement board and the spectral bound for cross-block forbidden entries. Checked both sides of the invalid-entry exposure, the norm estimate regardless of prior placements, cut scaling at the rotation threshold, and the exact degree accounting of the circulant example. No independent review or unrestricted resolution is claimed.
