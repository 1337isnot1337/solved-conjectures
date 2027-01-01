# Lean formalization of the irrational-translate theorem

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#3995](https://github.com/1337isnot1337/solved-conjectures/pull/3995).

This formalizes the [written proof](PROOF.md) with **one published theorem assumed as a hypothesis**: Benoist–Quint, Annals of Mathematics 174 (2011), [Corollary 1.2(b)](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n2-p08-p.pdf#page=2). It is therefore a partial formalization: the main conclusions are conditional on that theorem. There is no added axiom.

## The assumed theorem

`BenoistQuint` says: for every $`d\ge2`$, every lattice $`\Lambda`$ in $`\mathrm{SL}_d(\mathbb R)`$ and every Zariski dense subsemigroup $`\Gamma`$, each infinite closed subset $`F`$ of $`\mathrm{SL}_d(\mathbb R)/\Lambda`$ with $`\Gamma F\subseteq F`$ is the whole space. The source states this for every connected real quasi-simple Lie group; the hypothesis is the case of the groups $`\mathrm{SL}_d(\mathbb R)`$.

A lattice (`IsLatticeSL`) is a discrete subgroup with a measurable set of finite Haar measure meeting every coset. Zariski density (`ZariskiDenseSL`) means that a polynomial in the matrix entries vanishing on $`\Gamma`$ vanishes on $`\mathrm{SL}_d(\mathbb R)`$. The proof uses the hypothesis only for $`d=2`$, $`\Lambda=\mathrm{SL}_2(\mathbb Z)`$ and the block semigroup, and proves both of the required properties.

## Definitions

- `digitSet N` is the set of limits of the continued fractions $`[0;d_1,d_2,\ldots]`$ with $`1\le d_i\le N`$.
- `badlyApproximable` is the set of reals $`x`$ with some $`\varepsilon\gt 0`$ such that $`q^2\lvert x-p/q\rvert\ge\varepsilon`$ for all integers $`p`$ and $`q\ge1`$.
- `ProjectivelyRational a b c d` says that $`(a,b,c,d)`$ is a nonzero real multiple of a rational quadruple.
- `Branching μ η` is a lower bound for a law $`\mu`$ on sequences: after every finite history, each next letter has conditional probability at least $`\eta`$. Here the letters are the two-digit blocks.
- `μH[δ]` is Mathlib's Hausdorff measure on the reals and `dimH` its Hausdorff dimension.

## Main statements

**Lean excerpt**

```lean
theorem irrational_translate (hBQ : BenoistQuint) (N : ℕ) (hN : 2 ≤ N) (θ : ℝ)
    (hθ : Irrational θ) :
    μH[(dimH (digitSet N)).toReal]
      (((fun x : ℝ => x + θ) '' digitSet N) ∩ badlyApproximable) = 0
```

By `translate_measure_pos`, which needs no hypothesis, the translate has positive and finite measure, so the statement is not empty. `irrational_translate_full` says that the points that are not badly approximable carry its full measure.

`mobius_image` gives the same conclusion for the image of $`F_N`$ under $`x\mapsto(ax+b)/(cx+d)`$, with $`ad-bc\ne0`$ and $`(a,b,c,d)`$ not projectively rational; the pole is excluded from the domain.

`ae_mobius_of_branching` is the statement for laws. If $`N\ge2`$, $`\mu`$ is a probability law on block sequences with `Branching μ η` for some $`\eta\gt 0`$, and $`H`$ is a Möbius map as above, then for $`\mu`$-almost every sequence the coded point $`x`$ is not the pole of $`H`$ and $`H(x)`$ is not badly approximable.

## Steps proved without the hypothesis

| Step in the written proof | Lean theorems |
| --- | --- |
| Section 1, Zariski density of the inverse blocks and the group they generate | `zariskiDense_Gam`, `group_closure_Gam` |
| Section 1, countably many points with finite orbit; finite invariant sets consist of them | `countable_finiteOrbitPoints`, `finite_invariant_subset` |
| $`\mathrm{SL}_2(\mathbb Z)`$ is a lattice | `isLatticeSL_Lam` |
| Section 2, almost sure invariance of the set of accumulation points | `ae_accumulation_invariant` |
| Section 4, $`0\lt\mathcal H^\delta(F_N)\lt\infty`$ and uniform branching of the normalized measure | `digitSet_regular`, `exists_hausdorff_law` |

The written proof cites Simmons–Weiss for the positivity and finiteness of $`\mathcal H^\delta(F_N)`$; the Lean development proves it. Section 2 as a whole is `ae_not_isCompact_closure_walk`, which uses the hypothesis. The Mahler compactness criterion needed for Sections 2 and 3 is also proved.

## Differences from the written proof

- The local charts near a finite-orbit point are written with $`g-1`$ instead of the exponential map.
- The transfer to rational approximation (Section 3) is a direct estimate on a short lattice vector and does not introduce the matrices $`D_q`$.

The comparison with earlier literature in the last section of the written proof is not a mathematical statement and is not formalized.

## Source

- [Main theorems and the transfer](../../lean/Conjectures/SimmonsWeissHausdorff.lean)
- Modules: [continued fractions](../../lean/Conjectures/SimmonsWeissHausdorff/Basic.lean), [dimension](../../lean/Conjectures/SimmonsWeissHausdorff/Dim.lean), [regularity](../../lean/Conjectures/SimmonsWeissHausdorff/Regular.lean), [lattices and the hypothesis](../../lean/Conjectures/SimmonsWeissHausdorff/Lattice.lean), [covolume](../../lean/Conjectures/SimmonsWeissHausdorff/Covolume.lean), [block semigroup](../../lean/Conjectures/SimmonsWeissHausdorff/Arithmetic.lean), [conditional laws](../../lean/Conjectures/SimmonsWeissHausdorff/Trials.lean), [noncompactness](../../lean/Conjectures/SimmonsWeissHausdorff/Walk.lean)
