# Noncrystalline pinned patches force expansion between anchors

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is an exact boundary criterion; it does not show that minimizers meet the criterion or prove the conjecture.

## A pinned comparison identity

Let $`p`$ be a finite-multiplicity exact optimizer. Take a nonempty set $`S`$ of strictly interior sites and let $`B`$ be their exterior unit-contact neighbors. Let $`E`$ consist of the unit edges with at least one endpoint in $`S`$. There are strictly positive edge weights $`w_e`$, depending only on the actual optimizer and $`S`$, with the following property. For any placement $`q`$ of $`S\cup B`$ in the plane, let $`Hq_B`$ agree with $`q_B`$ on $`B`$ and be $`w`$-harmonic on $`S`$. Then
```math
\sum_{a\lt b\in B} c_{ab}
   \bigl(|p_a-p_b|^2-|q_a-q_b|^2\bigr)
 =\sum_{ij\in E} w_{ij}(1-|q_i-q_j|^2)
  +\sum_{ij\in E} w_{ij}
       |(q-Hq_B)_i-(q-Hq_B)_j|^2. \tag{1}
```
Here $`c_{ab}\ge 0`$ and $`c_{ab}>0`$ exactly when $`a,b`$ are joined by a path whose intermediate sites lie in $`S`$. Thus each connected component of the internal unit graph supplies a complete reduced graph on the anchors that it touches.

**Consequences.** Suppose $`|q_i-q_j|\le1`$ on $`E`$. If every pair with $`c_{ab}>0`$ satisfies $`|p_a-p_b|\le|q_a-q_b|`$, equality holds in every such anchor comparison, every edge of $`q`$ has length one, and $`q=Hq_B`$. For a connected $`S`$ this implies $`p`$ and $`q`$ agree up to one planar isometry on all of $`S\cup B`$: their full labeled anchor metrics coincide, and after aligning the anchors their harmonic extensions coincide. In particular a noncongruent shorter-edge comparison must have at least one anchor pair that is strictly **longer in the actual packing**. Its positive weighted squared excess must account for both the weighted contractions on other pairs and the right side of (1). The criterion applies component by component if $`S`$ is disconnected.

## Why all the weights can be positive

Freeze the complement and allow velocities on $`S`$. Define the row $`g_{ij}(v)=(p_i-p_j)\cdot(v_i-v_j)`$ for $`ij\in E`$, with velocity zero on $`B`$. If a nonzero $`v`$ satisfies all $`g_{ij}(v)\ge0`$, the straight motion $`p_i+t v_i`$ preserves unit lower bounds on $`E`$ by the squared-distance expansion. All other separations involving moving sites are slack; all diameter constraints involving moving sites are slack because the sites are strictly interior. Thus for small positive $`t`$ these are still exact optimizers with the hull fixed. They give infinitely many isometry classes: all distances from each moving site to three fixed noncollinear hull sites cannot be constant, and each full labeled distance matrix can represent any fixed unlabeled isometry class with at most finitely many labelings.

The velocity cone is therefore zero. By the strict alternative for a finite set of linear rows (the image subspace has no nonzero vector in the nonnegative orthant), there is a vector $`w>0`$ in the left kernel. Its equation on each $`i\in S`$ is $`\sum_j w_{ij}(p_i-p_j)=0`$, so $`p=Hp_B`$. Every component meets $`B`$, since otherwise a translation of the component supplies a nonzero feasible velocity. No mixed diameter-stress theorem is needed for this step.

## Eliminate the interior

Put $`\mathcal E(x)=\sum_{ij\in E}w_{ij}|x_i-x_j|^2`$, and let $`L`$ be the weighted graph Laplacian. The Dirichlet block $`L_{SS}`$ is positive definite, since zero energy with zero anchors implies zero on every anchored component. Harmonicity gives the orthogonal split $`\mathcal E(x)=\mathcal E(Hx_B)+\mathcal E(x-Hx_B)`$. The reduced matrix for the first term is $`L_{BB}-L_{BS}L_{SS}^{-1}L_{SB}`$. Its row sums are zero. The inverse Dirichlet block is nonnegative and has strictly positive entries within each component of $`S`$. For example, a nonnegative point source produces a nonnegative solution by the minimum principle, and a zero at any site of the source component would propagate along all its positive-weight edges to the source, a contradiction. The reduced matrix therefore has off-diagonal entries $`-c_{ab}`$ with exactly the asserted signs and support. This is the standard graph Schur complement; see [Dörfler and Bullo, Kron Reduction of Graphs](https://arxiv.org/abs/1102.2950). Subtract the reduced energies for $`p`$ and $`q`$, use $`p=Hp_B`$ and $`\mathcal E(p)=\sum_E w_e`$, and obtain (1). All terms use unordered pairs once.

## Use in the near-triangular patches

Suppose $`S\cup B`$ has an injective sitewise labeling $`q`$ in one unit triangular lattice with errors at most $`\epsilon<(\sqrt3-1)/2`$ in some common frame. Each actual unit edge must be a nominal unit step: the labels differ by at most $`1+2\epsilon<\sqrt3`$. Now the first sum on the right of (1) vanishes. For each internally connected $`S`$ we have a dichotomy:
- the labeled patch including its anchors is congruent to the nominal lattice placement;
- some pair of anchors has strictly greater actual distance than its nominal lattice distance.

This rules out asymmetric shear or bends in a pinned patch if the collar is a nonexpanding placement of the nominal anchors. A purely combinatorial certificate for an individual nonexpanding pair is a contact chain whose successive nominal edges all point in the same direction: its actual total length equals the nominal chord, so the actual chord is at most that length. In particular, for a four-anchor cut, certifying five pairs by this method (or another distance bound) isolates the sixth as a necessary expanding pair in any noncrystalline patch. This is conditional on the chain topology: approximate triangular order by itself does not provide these straight nominal chains, and closeness alone gives no sign on anchor excesses.

**Arithmetic check.** For two interiors at $`(0,0),(1,0)`$, use four anchors $`(-1/2,\pm\sqrt3/2),(3/2,\pm\sqrt3/2)`$, each touching the closer interior. All five weights can be one. The reduced coefficients are $`3/8`$ within either two-anchor group and $`1/8`$ across groups. In the test comparison $`q=p/2`$ except for a $`1/4`$ horizontal shift at the first interior, the left side of (1) is $`240/64`$, while the slack and residual terms are $`228/64`$ and $`12/64`$. This checks the factors with exact squared lengths; the example is a test of the pinned identity, not an optimal packing.
