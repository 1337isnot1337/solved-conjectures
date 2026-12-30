# Lean formalization of the results on Volterra values

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [the Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3889) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

This page describes the Lean version of the statements in [PROOF.md](PROOF.md). The main file is [VolterraValues.lean](../../lean/Conjectures/VolterraValues.lean). All names below are in the namespace `VolterraValues`.

**Status: partial.** Lean proves Theorem 1 and all corollaries for one parameter without assuming the three theorems below. For several parameters Lean proves (a) implies (b) on open sets and (b) implies (c) when `P` differs from `D`. On pseudoconvex open sets, the step from (c) to (a) and the first part of Corollary 3 use three explicit hypotheses from Hörmander’s book, `HullTheorem`, `OkaWeil` and `CousinOne`. Lean does not prove these three theorems.

## Definitions

The definitions are in [Defs.lean](../../lean/Conjectures/VolterraValues/Defs.lean), except where another file is named.

- A function is holomorphic on an open set if it is complex differentiable there (`DifferentiableOn ℂ`).
- `PSH v Ω`: the function `v` with values in the extended reals is upper semicontinuous on `Ω`, is nowhere $`+\infty`$, and satisfies the sub-mean value inequality on every closed complex disc in `Ω`. The mean value of `v` on the circle is replaced by the mean values of its continuous majorants. The constant $`-\infty`$ is allowed.
- `IsPseudoconvex Ω`: `Ω` is open and has a continuous plurisubharmonic exhaustion function.
- `IsPolar P`: every compact subset of the plane set `P` has logarithmic capacity 0. The capacity is `DiscriminantsAndCapacity.logCapacity` from an earlier formalization in this repository. It is defined by the logarithmic energy of probability measures. As a test, `not_isPolar_closedBall` shows that a disc of positive radius is not polar.
- `Ell2` is the sequence space $`\ell^2`$ (Mathlib’s `lp` with exponent 2). `IsVolterra T` says that `T` is a compact operator with spectrum $`\{0\}`$. `IsHolCompact T D` says that `T` is holomorphic on `D` with respect to the operator norm and that its values on `D` are compact.
- `IsAnalyticMultifunction K D`: on `D` the values are nonempty compact plane sets, `K` is upper semicontinuous, and the complement of the graph in $`D\times\mathbb C`$ is pseudoconvex. The written proof uses this form of the definition too. That it agrees with the definition by subharmonic functions is a theorem of Słodkowski, which is not formalized.
- `IsSeqWithLimit K a` ([Multi.lean](../../lean/Conjectures/VolterraValues/Multi.lean)): `K` consists of `a` and the terms of a sequence that converges to `a`. This includes the finite sets that contain `a`.
- `polyHull K` ([Multi.lean](../../lean/Conjectures/VolterraValues/Multi.lean)) is the polynomial hull of `K`.
- `CondA D P`, `CondB D P`, `CondC D P` (main file) are the conditions (a), (b) and (c) of Theorem 1. In `CondC` the plurisubharmonic function is not identically $`-\infty`$ on `D`.

## The three hypotheses

They are stated for all pseudoconvex open sets of $`\mathbb C^N`$ and all `N`. The references are to L. Hörmander, *An Introduction to Complex Analysis in Several Variables*.

- `HullTheorem` (Theorem 4.3.4): if a plurisubharmonic function is larger at a point than at every point of a compact set, then the modulus of some holomorphic function on the open set has the same property.
- `OkaWeil` (Theorem 4.3.2): a function that is holomorphic near a holomorphically convex compact set is a uniform limit on this set of functions that are holomorphic on the whole open set.
- `CousinOne` (Theorem 5.5.1): if a pseudoconvex open set is the union of two open sets `A` and `B`, then every holomorphic function on the intersection of `A` and `B` is a difference `b - a` with `b` holomorphic on `B` and `a` holomorphic on `A`.

Lean proves the part of Fact 3 used here. For a nonempty holomorphically convex compact set, `exists_pseudoconvex_nhd` gives a pseudoconvex open neighbourhood inside the prescribed open neighbourhood. The written statement also supplies a holomorphically convex compact set containing that open neighbourhood.

## Theorem 1

- `exists_rank_one_family`: the step from (a) to (b) for an open set `D` of a finite dimensional complex space. For a given `F` there are a weighted shift with positive weights that is a Volterra operator, and a holomorphic `T` with compact values, such that `T z` minus the shift has rank at most one for all `z`. The spectrum of `T z` is given by formula (1) of the written proof. The points of `D` with Volterra values are exactly the points where `F (z, ·)` has no zeros.
- `condA_condB` and `condB_condC`: (a) implies (b), and (b) implies (c) if `P` is not `D`. Here `D` is any open set. The proof of the second implication includes the theorem of Vesentini that the logarithm of the spectral radius is plurisubharmonic (`psh_log_spectralRadius`), and it works on every nontrivial complex Banach space (`volterra_values_psh`).
- `theorem1_plane`: for a connected open set `D` of the plane and `P` different from `D`, the conditions (a), (b) and (c) are equivalent, and they hold if and only if `P` is polar and closed in `D`. This uses none of the three hypotheses.
- `plane_infinite_zeros`: for a polar set that is closed in a plane open set there is an `F` as in (a) that has infinitely many zeros for every point outside `P`.
- `theorem1_of`: for a pseudoconvex open set `D` of $`\mathbb C^d`$ and `P` different from `D`, the conditions (a), (b) and (c) are equivalent, **if the three hypotheses hold**. `D` need not be connected.
- `condC_infinite_zeros_of`: under the three hypotheses, (c) gives an `F` as in (a) with infinitely many zeros for every point of `D` outside `P`.
- `plane_rank_one`: the addendum to (b) for one parameter, without the three hypotheses. There are a fixed Volterra operator `S` and a `T` such that `T z - S` has rank at most one, the Volterra points are exactly the points of `P`, and the spectrum of `T z` is infinite for every other `z` in `D`. `condC_rank_one_of` is the same statement for several parameters, from the three hypotheses.

Proposition 5 is `planar_prop5` for one parameter, for a polar set that is closed in `D` ([Planar.lean](../../lean/Conjectures/VolterraValues/Planar.lean)), and `prop5_of` for several parameters, from the three theorems on the product of the parameter space with $`\mathbb C`$ ([General.lean](../../lean/Conjectures/VolterraValues/General.lean)). Section 4 of the written proof is `exists_product` ([Entire.lean](../../lean/Conjectures/VolterraValues/Entire.lean)).

## Corollaries and answers

None of the statements in this list has a hypothesis from several complex variables, except `corollary3_of`.

- `corollary2`: Corollary 2, in both directions, for connected open sets of the plane.
- `white_question`: a holomorphic `T` on the plane whose Volterra points are exactly 0 and the numbers $`1/n`$ with $`n\ge1`$. This answers White’s question in the negative.
- `white_question_uncountable`: the set of Volterra points can be an uncountable compact set.
- `problemF`: for a polar set `P` that is closed in a plane open set `D` there is a `T` such that the spectrum of `T z` and the constant set $`\{0\}`$ are analytic multifunctions on `D`. Their values are finite sets or null sequences, together with 0, and they agree exactly on `P`. `problemF_negative` is the resulting negative answer to Problem F, with agreement exactly at 0 and the points $`1/n`$.
- `corollary3_of`: the first part of Corollary 3 for a pseudoconvex open set of a finite dimensional complex space, **from the three hypotheses**. `corollary3_plane` is the case of one parameter without the three hypotheses.
- `corollary3_negative`: the set $`\{0\}\times\{|w_2|\le\frac12\}`$ is closed and is contained in the $`-\infty`$ set of a plurisubharmonic function on the unit bidisc, but there is no `f` as in Corollary 3 for it. It is enough to require one isolated zero for every parameter outside the set. The statement also says that the bidisc is pseudoconvex and connected.
- `corollary4`: Corollary 4, for every closed polar set.
- `problemG`: a non-constant analytic multifunction on the plane whose values are polynomially convex and for which uncountably many points lie outside the union of the hulls.
- `elementary_family` ([Elementary.lean](../../lean/Conjectures/VolterraValues/Elementary.lean)): the construction of Section 6. `white_question_elementary` is the operator version.
- `remark2` compares the sets in Remark 2. `remark4` proves the corrected statement below.

**Erratum to Remark 4.** Let $`f:\mathbb C\times D\to\mathbb C`$ be holomorphic with no identically zero fibre. The set `P` of parameters with zero-free fibres is closed in `D`. Each parameter has a neighbourhood $`U\subset D`$ where either $`P\cap U=U`$ or $`P\cap U`$ satisfies (c) in $`U`$. The first case occurs for $`f\equiv1`$. The local `PSH` witness can then be identically $`-\infty`$, which `CondC` excludes.

## Differences from the written proof

- For one parameter the main step does not use several complex variables. Each approximant in `planar_prop5` is a polynomial in `u` whose coefficients are holomorphic in `z`. Its logarithm is changed coefficient by coefficient with Hermite interpolation at the zeros of polynomials that are very small on the current compact part of `P`. The limit is entire in `u`. The zeros over `P` are removed over one small disc at a time ([Step.lean](../../lean/Conjectures/VolterraValues/Step.lean), [Planar.lean](../../lean/Conjectures/VolterraValues/Planar.lean)).
- Evans’s theorem is neither used nor assumed. For a polar set that is closed in a connected plane open set, and is not the whole set, (c) follows from (a) and (b).
- The fact that the $`-\infty`$ set of a subharmonic function has capacity 0 is proved directly ([Potential.lean](../../lean/Conjectures/VolterraValues/Potential.lean)).
- For several parameters the open mapping theorem is not used in Step 2 of Proposition 5. The solution of the Cousin problem for the logarithm is corrected by a global approximation.
- The second part of Corollary 3 uses Remark 4 and the implications from (a) to (c) in place of the theorem of Lelong and Tsuji.

## Not covered

- Proofs of the three hypotheses.
- Remark 1, which rests on White’s Theorem 5.1, and Remark 3 on Stein manifolds.
- The theorem of Aupetit and Zraïbi and the history of the questions, which the results do not use.
