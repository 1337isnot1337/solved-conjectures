# Lean formalization of the uniform density of sewing functions of every type

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#4000](https://github.com/1337isnot1337/solved-conjectures/pull/4000). See [Problem 6.63 in Hayman and Lingham](https://arxiv.org/pdf/1809.07200#page=141).

The [written proof](PROOF.md) is formalized completely, with no assumed theorem. The target is the question of C. Constantinescu, Problem 6.63 in [Hayman and Lingham, Research Problems in Function Theory](https://arxiv.org/pdf/1809.07200).

- `ConstantinescuSewing.dense_sewing` is Theorem 1 with all parts (a), (b) and (c).
- `ConstantinescuSewing.not_hyperbolic_stable` is the negative answer to the question, for every hyperbolic $`\alpha`$.
- `ConstantinescuSewing.not_parabolic_stable` is the same statement for parabolic functions.
- `ConstantinescuSewing.dense_parabolic` and `ConstantinescuSewing.dense_hyperbolic` say that close to every sewing function there is a parabolic one that is not hyperbolic, and a hyperbolic one that is not parabolic.
- `ConstantinescuSewing.exists_hyperbolic` and `ConstantinescuSewing.exists_parabolic` show that both classes are not empty.

[Lean source](../../lean/Conjectures/ConstantinescuSewing.lean), with the definitions in [the module Surface](../../lean/Conjectures/ConstantinescuSewing/Surface.lean) and in [the module Grid](../../lean/Conjectures/ConstantinescuSewing/Grid.lean).

## Statements

**Lean excerpt**

```lean
theorem dense_sewing (α : SewingFunction) (ε : ℝ → ℝ) (hε : ContinuousOn ε (Ioi 0))
    (hpos : ∀ x, 0 < x → 0 < ε x) (ρ : ℝ≥0∞) (hρ : 1 < ρ) :
    ∃ β : SewingFunction, β.start = α.start ∧
      (∀ x, 0 < x → |β x - α x| < ε x) ∧
      (∃ V ⊆ Ioi (0 : ℝ), (∀ m M : ℝ, 0 < m → (V ∩ Icc m M).Finite) ∧
        ∀ x, 0 < x → x ∉ V → AnalyticAt ℝ β x ∧ 0 < deriv β x) ∧
      DefinesSewing β ∧ (∀ s s' : ConformalStructure β, s.Same s') ∧
      ∀ s : ConformalStructure β, ∃ Ψ J, s.ConformalMap univ (annulus 1 ρ) Ψ J ∧
        comap (fun z => ‖Ψ (emb β z)‖ₑ) (𝓝 ρ) ⊓ 𝓟 Hs = comap re atTop ⊓ 𝓟 Hs ∧
        endFilter β = comap (fun x => ‖Ψ x‖ₑ) (𝓝 ρ)
```

In words: let $`\alpha`$ be a sewing function, $`\varepsilon`$ a positive continuous function on the positive half-line, and $`1\lt\rho\le\infty`$. Then there is a sewing function $`\beta`$ with $`\beta(0)=\alpha(0)`$ and $`|\beta-\alpha|\lt\varepsilon`$. It is real analytic with positive derivative outside a set that has finitely many points in each interval $`[m,M]`$ with $`m>0`$. It defines a conformal sewing. Any two conformal structures of its surface are the same. For every conformal structure there is a conformal map $`\Psi`$ of the surface onto the annulus

```math
\{z:1\lt|z|\lt\rho\},
```

and $`\mathop{\mathrm{Re}}z\to\infty`$ in the half-strip corresponds to $`|\Psi|\to\rho`$. This correspondence is an equality of filters, so it holds in both directions.

**Lean excerpt**

```lean
theorem not_hyperbolic_stable (α : SewingFunction) (_ : Hyperbolic α) :
    ¬ ∃ ε : ℝ → ℝ, ContinuousOn ε (Ioi 0) ∧ (∀ x, 0 < x → 0 < ε x) ∧
      ∀ β : SewingFunction, DefinesSewing β → (∀ x, 0 < x → |β x - α x| < ε x) →
        Hyperbolic β
```

## Definitions

- `SewingFunction` is an increasing homeomorphism of $`(0,\infty)`$ onto $`(\beta(0),\infty)`$ with $`\beta(0)\ge0`$. The field `start` is $`\beta(0)`$.
- `Hs` is the half-strip, and `Hb a` is the half-strip with the half-lines $`(0,\infty)`$ and $`i+(a,\infty)`$.
- `Sewn β` is the surface $`X_\beta`$: the quotient of `Hb β.start` by the identification of $`x`$ with $`\beta(x)+i`$, with the quotient topology. `emb β` is the map from points of `Hb β.start` to the surface.
- `ConformalStructure β` is the structure of a complex manifold of dimension one on `Sewn β`, with this topology, for which the inclusion of the half-strip is holomorphic. `DefinesSewing β` says that there is one. We do not ask that the surface is Hausdorff with a countable base. The surfaces of Theorem 1 have both properties, because they are homeomorphic to an annulus (`ConformalStructure.ConformalMap.t2_secondCountable`).
- `Same` says that the identity map is holomorphic in both directions between two conformal structures.
- `ConformalMap` is a pair of holomorphic maps, inverse to each other, between an open subset of the surface and a subset of the plane.
- `endFilter β` is the filter of neighbourhoods of the end $`\infty`$.
- `EndModel ρ` says that a neighbourhood of the end is conformally equivalent to an annulus $`\{r\lt|z|\lt\rho\}`$ with the end at $`|z|\to\rho`$. `Hyperbolic β` and `Parabolic β` say that `β` has a conformal structure with this property for some finite $`\rho`$, or for $`\rho=\infty`$. `ConformalStructure.not_both` proves that no conformal structure has both properties. By `not_hyperbolic_and_parabolic`, a function with a unique conformal structure is not both hyperbolic and parabolic.

## The proof

The proof follows the written one. Mathlib has no complete Riemann mapping theorem, no Carathéodory theorem and no harmonic measure, so the submodules prove what is needed.

- `RiemannMap`, `Reflection`, `BoundaryExtension`, `BoundaryInjective` and `HalfPlane` contain the Riemann mapping theorem and the homeomorphic boundary extension for simply connected domains in the right half-plane whose boundary is a curve that is an analytic arc outside a countable set. This is the only case needed here.
- `Compare` contains Lemma 2. The harmonic measure of a boundary arc is represented by the difference of the arctangents of the boundary values of the map onto the upper half-plane, and its monotonicity comes from the Schwarz lemma at the boundary.
- `Choice` contains Lemma 3 as a statement about tolerances, and `Construction` contains the inductive choice of the zigzag.
- `Tiling`, `Weld`, `Model`, `Sewing`, `Embedding`, `Regular` and `Structure` contain Lemma 1. `Grid` and `Uniform` contain the grid and Lemma 4.

Some choices differ from the written proof without changing the result. The strip has another parametrization, the point $`q_k`$ of the upper side is found as a vertex of the boundary curve, and the grid has intervals that need not be symmetric about the points $`x_k`$ and $`y_k`$.

## Scope

The introduction of the written proof recalls that the surface of every function that defines a conformal sewing is an annulus whose end is hyperbolic or parabolic. This general classification is background and is not formalized. It is not used: the two classes are defined by the property of the end, and Theorem 1 gives the annulus for the functions that it constructs. The historical remarks in Section 5 are not formalized.
