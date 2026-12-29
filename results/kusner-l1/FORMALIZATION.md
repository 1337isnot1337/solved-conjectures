# Lean formalization of the commuting-symmetry theorem

The module [`KusnerL1Symmetry`](../../lean/Conjectures/KusnerL1Symmetry.lean) formalizes the [sharp Manhattan bound with commuting symmetries](symmetry.md) in full, including its equality case, its unsigned variant and both sufficient conditions. It follows the written argument and assumes no part of it. The other partial results for this problem, on the neighbouring pages of this result directory, are not formalized; see the list at the end.

## Main statements

The points are an indexed family `p : ι → Fin d → ℝ` with `Fintype.card ι` $= m \ge 2$ and `l1dist (p i) (p j) = 1` for $i \ne j$. Here `l1dist x y` is $`\sum_k \lvert x_k - y_k\rvert`$. The family is injective because the distance is nonzero. Symmetries are maps $`g : \mathbb R^d \to \mathbb R^d`$. `IsSignedCoordPerm g` means $`(gx)_k = \varepsilon_k x_{\sigma(k)}`$ for some permutation $\sigma$ and signs $`\varepsilon_k = \pm 1`$. `IsCoordPerm g` is the unsigned case. A matrix `A : Matrix ι ι ℝ` satisfies `IsInvariantMatrix G p A` when $`A_{i'j'} = A_{ij}`$ whenever $`g(p_i) = p_{i'}`$ and $`g(p_j) = p_{j'}`$ for some $g \in G$. `crossPolytope d` is the set of vectors `Pi.single j s` with $`s = \pm 1/2`$, that is $`\{\pm e_j/2\}`$.

- `KusnerL1Symmetry.kusner_l1_commuting_symmetry`. Let $G$ be a set of signed coordinate permutations. Suppose it maps every point to a point, acts transitively on the points, and any two $G$-invariant real matrices on the points commute. Then $m \le 2d$. If $m = 2d$ the set of points is exactly $`\{\pm e_j/2\}`$.
- `KusnerL1Symmetry.kusner_l1_commuting_symmetry_unsigned`. With ordinary coordinate permutations and the same hypotheses, $m \le d$.
- `KusnerL1Symmetry.kusner_l1_transitive_abelian`. The sharp bound and the equality case hold for a transitive set of signed coordinate permutations that preserve the points and commute pairwise on the points, that is $`g(h(p_i)) = h(g(p_i))`$ for all $g, h \in G$ and all $i$. Only the permutation group induced on the points has to be abelian, so this covers every transitive abelian action in either reading of the source. `commute_of_commuting_transitive` proves the commutation hypothesis from these assumptions.
- `KusnerL1Symmetry.kusner_l1_pair_swaps`. The same conclusion holds when every two points are interchanged by some symmetry in $G$. `commute_of_pair_swaps` proves that invariant matrices are then symmetric and commute.
- `KusnerL1Symmetry.kusner_l1_transitive_abelian_unsigned` gives the unsigned bound $m \le d$ for a transitive set of ordinary coordinate permutations that commute on the points.
- `KusnerL1Symmetry.example_hypotheses_hold` checks that the hypotheses can all be met: the points $`\pm e_1/2`$ of $`\mathbb R^1`$ with $`G = \{\mathrm{id}, -\mathrm{id}\}`$. `example_conclusion` applies `kusner_l1_transitive_abelian` to it.
- `KusnerL1Symmetry.kusner_l1_commuting_symmetry_group` is the source's group form. It takes a subgroup `H` of `Equiv.Perm (Fin d → ℝ)` whose elements are signed coordinate permutations and the points translated by their `centroid`. The equality conclusion is about the translated set.

**Lean excerpt**

```lean
theorem kusner_l1_commuting_symmetry (p : ι → Fin d → ℝ) (h2 : 2 ≤ Fintype.card ι)
    (hequi : ∀ i j, i ≠ j → l1dist (p i) (p j) = 1)
    (G : Set ((Fin d → ℝ) → Fin d → ℝ)) (hG : ∀ g ∈ G, IsSignedCoordPerm g)
    (hpres : ∀ g ∈ G, ∀ i, ∃ j, g (p i) = p j)
    (htrans : ∀ i j, ∃ g ∈ G, g (p i) = p j)
    (hcomm : ∀ A B : Matrix ι ι ℝ, IsInvariantMatrix G p A → IsInvariantMatrix G p B →
      A * B = B * A) :
    Fintype.card ι ≤ 2 * d ∧ (Fintype.card ι = 2 * d → Set.range p = crossPolytope d)
```

## Relation to the written statement

The hypotheses are those of the written theorem, slightly weakened. $G$ need only be a set of maps, so a group is a special case. The main theorem does not require the centroid to be at the origin. The source assumes it only to fix the coordinates in which $G$ acts linearly, and in the equality case the conclusion forces it. The commutation hypothesis quantifies over all real matrices on the points that are invariant under $G$, as in the source.

## Proof structure

The proof follows [the written argument](symmetry.md).

**Finite threshold sums.** The integrals over thresholds become finite sums. `thrSet p` is the set of breakpoints, zero together with all $`\lvert x_j\rvert`$, and `wt S t` is the length of the interval from $t$ to the next breakpoint. `sum_wt_indicator` shows that the weighted sum of $`\mathbf 1_{t\lt c}`$ over the breakpoints is $`c-\min S`$, by induction on the breakpoints below $c$.

**Gram identity.** `thr p t` is the matrix $`(T_t)_{u,x}=\mathbf 1_{\langle u,x\rangle>t}`$ on the $2d$ oriented axes $u$. `gram_thr` proves identity (1) of the source as an exact matrix identity:

```math
\sum_{t} w_t\, T_t^{\mathsf T} T_t = \tfrac12 I + \left(R-\tfrac12\right) J .
```

Here $R$ is the common Manhattan norm of the points. It is constant because signed permutations preserve the norm (`IsSignedCoordPerm.l1norm_eq`), and $R \ge 1/2$ by the triangle inequality. `common_kernel_thr` deduces that the maps have zero common kernel.

**Rank-maximal combination.** `observation` is the linear algebra observation. It chooses a combination $L$ with kernel of least dimension. `perturb` shows that $L+tT$ has a smaller kernel for some $t\ne 0$ whenever some $T$ is nonzero on $\ker L$. It uses that $L^{\mathsf T}L$, $L^{\mathsf T}T$ and $T^{\mathsf T}T$ are invariant and hence commute, which gives the orthogonality in the source. Injectivity on the complement for small $t$ comes from an antilipschitz bound in finite dimension. An injective intertwiner gives $`m \le \lvert Y\rvert`$ (`card_le_of_injective`).

**Equality.** `eq_case_core` replaces the source's orthogonal intertwiner $`L(L^{\mathsf T}L)^{-1/2}`$ by an argument with no square root. When $m=2d$ the injective $L$ is invertible, each $T_t$ factors as $`L N_t`$ with $`N_t`$ invariant, and commutation gives $`\Gamma_Y L = L \Gamma_X`$ for the two integrated Gram matrices. With transitivity this gives $`\Gamma_Y = \tfrac12 I + (R-\tfrac12)\,\delta^{-1}(L\mathbf 1)\mathbf 1^{\mathsf T}`$. Opposite axes have disjoint supports (`gram_thr_opposite`), so $R = 1/2$. `range_eq_crossPolytope_of_norm_half` then shows the points are $`\{\pm e_j/2\}`$, as in the source's support-counting argument.

**Unsigned case.** The proof uses the matrices `thrU p t` $`=(\mathbf 1_{x_j>t})`$ with breakpoints at every coordinate value and one breakpoint below all of them, which forces coordinate sum zero. On zero-sum vectors the integrated Gram form is $`\tfrac12\lVert v\rVert^2`$ (`common_kernel_thrU`).

## Verification

`lake build Conjectures.KusnerL1Symmetry` succeeds with Lean 4.35.0 and Mathlib v4.35.0. The module uses narrow Mathlib imports and contains no `sorry`, custom axiom or `native_decide`. `#print axioms` for each of the six main theorems and for `example_conclusion` reports only `propext`, `Classical.choice` and `Quot.sound`. The module is imported by `lean/Conjectures.lean`, and the main theorems are in the axiom audit of `scripts/verify_lean.sh`.

## Not formalized

- The [axis-pairs theorem](axis-pairs.md) is not formalized. This is the sharp bound under transitivity on unordered pairs of coordinate indices, with several point orbits allowed. Its proof uses decompositions of orthogonal representations into irreducibles, derangement and character counts, and, for the equality case, a consequence of Peisert's classification of self-complementary arc-transitive graphs. None of this is formalized, not even with Peisert's classification as a stated hypothesis.
- The general asymptotic bound $`(d/\pi)\log d + O(d\sqrt{\log d})`$ from [complementary cut sizes](reflection.md) is not formalized. Neither are the [joint estimate](joint.md), the [single-coordinate optimization](chain.md) or the [finite-gap correction](spacing.md).
- The Lean statements here treat restricted classes. For the failure of the unrestricted $`2d`$ bound, see [the counterexamples reported by Chalmers and Ziegler](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kusner-l1/README.md).
