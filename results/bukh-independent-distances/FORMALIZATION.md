# Lean formalization

[Bukh’s question, p. 21 before Theorem 22](https://arxiv.org/pdf/math/0703856#page=21) asks whether $`k`$ forbidden distances that are algebraically independent over the rationals give a chromatic number bounded in terms of the dimension alone. Lean proves the negative answer in every dimension $`d\ge2`$, with the [exact exponential rate](growth.md). No external theorem enters as a hypothesis. A separate development covers the [finite construction in dimension three](#the-finite-construction-in-dimension-three).

## The exact rate

The entry file is [`BukhRate.lean`](../../lean/Conjectures/BukhRate.lean).

- `exact_rate`: let $`B`$ be a nonempty compact set of positive distances and $`d\ge2`$. Then $`0\lt m\le1/2`$. For every $`k`$ we have $`m^{-k}\le I_k(B)\le M_k(B)\lt\infty`$, and both $`I_k(B)^{1/k}`$ and $`M_k(B)^{1/k}`$ tend to $`1/m`$. The written theorem has a finite set $`B`$.
- `exists_independent_distances`: for every $`k`$ there are $`k`$ positive distances, algebraically independent over $`\mathbb Q`$, and a finite set of points of $`\mathbb R^d`$ that needs at least $`m^{-k}\ge2^k`$ colours. Here $`m`$ belongs to $`B=\{1\}`$.
- `exists_colorable_iff`: an arbitrary set of positive distances has a proper colouring with finitely many colours if and only if it lies in some $`[a,b]`$ with $`a\gt0`$.
- `avoidDensity_eq_sInf`: for an arbitrary set $`D`$ of positive distances, $`m_d(D)`$ is the infimum of the finite independence ratios. This is the second part of the [transfer theorem](transfer.md).
- `exists_maxChromatic_le`: the bound $`M_k(B)\le\lceil p^{-k}(1+k\log s)\rceil`$ for $`0\lt p\lt m`$, where $`s`$ depends only on $`p`$, $`B`$ and $`d`$.
- `exists_eq_maxChromatic` and `exists_eq_maxChromaticIndep`: both maxima are attained.

**Lean excerpt**

```lean
theorem exact_rate (hd : 2 ≤ d) {B : Set ℝ} (hB : IsCompact B) (hne : B.Nonempty)
    (hB0 : ∀ r ∈ B, 0 < r) :
    0 < avoidDensity d B ∧ avoidDensity d B ≤ 1 / 2 ∧
      (∀ k, (avoidDensity d B)⁻¹ ^ k ≤ ((maxChromaticIndep d B k).toNat : ℝ) ∧
        maxChromaticIndep d B k ≤ maxChromatic d B k ∧ maxChromatic d B k < ⊤) ∧
      Tendsto (fun k : ℕ => ((maxChromaticIndep d B k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) atTop
        (𝓝 (avoidDensity d B)⁻¹) ∧
      Tendsto (fun k : ℕ => ((maxChromatic d B k).toNat : ℝ) ^ ((k : ℝ)⁻¹)) atTop
        (𝓝 (avoidDensity d B)⁻¹)
```

**Definitions**

- `distGraph d D` joins two distinct points of `EuclideanSpace ℝ (Fin d)` when their distance lies in `D`. Colourings are those of Mathlib, with no measurability condition.
- `maxChromatic d B k` is the supremum of the chromatic numbers for the unions $`t_1B\cup\dots\cup t_kB`$ with positive factors. In `maxChromaticIndep d B k` the factors are also algebraically independent over $`\mathbb Q`$. Both are extended natural numbers.
- `avoidDensity d B` is the supremum of the upper densities of the Lebesgue measurable sets that contain no two points at a distance in $`B`$. The upper density is the upper limit, for $`R\to\infty`$, of the proportion of the cube $`[-R,R]^d`$ that the set covers.
- `Bound d D c` says that some finite family of points of $`\mathbb R^d`$ meets every set avoiding $`D`$ in at most a proportion $`c`$ of its members.

**Differences from the written proof**

- The lower bound does not use Bukh’s theorem on the density of $`t_1B\cup\dots\cup t_kB`$. It uses a version for finite families, `decouple`. If $`D`$ has the finite bound $`a`$ and $`B`$ the finite bound $`b`$, then $`D\cup tB`$ has the finite bound $`ab+\varepsilon`$ for all large $`t`$. For the proof, a set of points violating this bound would give a stationary random field on $`\mathbb R^d`$ whose correlations vanish at the forbidden distances. For a uniformly random isometry these correlations are small near a large sphere, which contradicts the two bounds.
- The colour bound follows directly from the finite bounds. Neither compactness nor measurable colourings are needed there.
- The random field is built as in Sections 1 to 4 of the [transfer proof](transfer.md), for scalar labels.
- The covering translates in the upper bound are chosen one after the other by averaging, not at random.

**Reused Lean**

The [modules in `PlaneRigidity`](../../lean/Conjectures/PlaneRigidity) are adapted from [Plasma AI’s formalization of Erdős problem 173](https://github.com/plasma-ai/erdos-173/tree/aecd9f4346a62acacbef0f430cadd86055866207), under the [Apache 2.0 license](../../lean/LICENSE-erdos-173). Most of them are files of [OpenAI’s collection](https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a) that Plasma AI changed. The [notice](../../lean/NOTICE-erdos-173) gives the origin of each part. They supply the rigidity theorem for the algebraic closure of $`\mathbb Q(x)`$, invariant means, the projection to continuous vectors, and measurable versions of continuous random fields. Each file states its source and its changes. The passage to one countable field for all distances is new here (`PlaneField.residual`).

| Module | Content |
|---|---|
| [`Field`](../../lean/Conjectures/BukhRate/Field.lean) | Rigidity over a countable field that contains the algebraic closure of $`\mathbb Q(x)`$ for each of its real elements |
| [`Law`](../../lean/Conjectures/BukhRate/Law.lean), [`Step`](../../lean/Conjectures/BukhRate/Step.lean), [`Project`](../../lean/Conjectures/BukhRate/Project.lean) | Stationary laws of labels, averages over rotations of a plane and projection to continuous vectors |
| [`Space`](../../lean/Conjectures/BukhRate/Space.lean), [`Iterate`](../../lean/Conjectures/BukhRate/Iterate.lean), [`Sample`](../../lean/Conjectures/BukhRate/Sample.lean) | Iteration over the coordinate planes and the random field on $`\mathbb R^d`$ |
| [`Density`](../../lean/Conjectures/BukhRate/Density.lean), [`Converse`](../../lean/Conjectures/BukhRate/Converse.lean) | Upper density, Lebesgue density points and the density identity |
| [`Shift`](../../lean/Conjectures/BukhRate/Shift.lean), [`Turn`](../../lean/Conjectures/BukhRate/Turn.lean), [`Decay`](../../lean/Conjectures/BukhRate/Decay.lean) | Haar measure on the isometries and the decay of averaged correlations |
| [`Decouple`](../../lean/Conjectures/BukhRate/Decouple.lean), [`Lower`](../../lean/Conjectures/BukhRate/Lower.lean) | Decoupling and the lower bound |
| [`Periodic`](../../lean/Conjectures/BukhRate/Periodic.lean), [`Cover`](../../lean/Conjectures/BukhRate/Cover.lean) | Periodic avoiding sets, coverings and the upper bound |
| [`Main`](../../lean/Conjectures/BukhRate/Main.lean), [`Finite`](../../lean/Conjectures/BukhRate/Finite.lean) | The rate and the finitely colourable sets of distances |

## The finite construction in dimension three

The entry file is [`BukhIndependentDistances.lean`](../../lean/Conjectures/BukhIndependentDistances.lean). For every $`q`$, `exists_finite_not_colorable` gives finitely many positive distances, algebraically independent over $`\mathbb Q`$, and a finite set of points of $`\mathbb R^3`$ whose distance graph is not $`q`$-colourable. `bukh_question_false_dim` gives the negative answer in every dimension from three up. This development shares only the distance graph and the choice of algebraically independent numbers with the proof of the exact rate.

Every step of [finite.md](finite.md) is proved in Lean; no external theorem enters as a hypothesis.

* `Fourier`: the Fourier test of Section 1 (`fourier_test`), via a discrete Fourier transform on a finite cyclic group and the centred colour vectors.
* `Scale`: the scale lemma of Section 3 (`scale_lemma`, at most two exceptional scales, by resonance, adjugates and $`\det B\mid L`$) and the cancellation estimate (`cancel_mean`).
* `Pairing` and `Averages`: the pairing bound $`Q\ge-f(\alpha)-g(\beta)`$ (`Setup.Q_bound`) and the sums of the costs over all scales (`Setup.sum_f_le`, `Setup.sum_g_le`).
* `Signs`: sign vectors with coordinate sum one, the involution $`s\mapsto2e_i-s`$, the random shift and the lattice obstruction (`Setup.lattice_obstruction`).
* `Field` and `Construct`: integer matrices realizing multiplication by $`C\zeta_u`$ and $`C\,\mathrm i c_t\zeta_u`$ in a rational basis of the number field (`field_lattice`), and the explicit parameters $`\epsilon=(100q)^{-2}`$, $`|U|=2(100q)^4`$, $`m=2(100q)^2`$, $`K=(100q)^4`$, $`J=100q+1`$, together with a scale base $`L`$ and an odd $`N`$ chosen large enough, satisfying every hypothesis (`construct`). Here $`K`$ is the resonance threshold of the scale lemma, and `construct` checks the cancellation condition $`1/|U|+1/(2K)\le\epsilon^2`$ for it.
* `Indep`: algebraically independent reals in prescribed open intervals (`exists_algIndep`), by countability of the algebraic closure.
* `Geometry` and `Main`: the linear map to $`\mathbb C\times\mathbb R=\mathbb R^3`$ and the step length $`|T(v+g)-T(v)|^2=2t_ir_i^2=D_i^2`$ (`Setup.dist_T_shift`), then the final theorems.

The final error budget is checked in Lean in the form

```math
 \left(\left(2\epsilon+\sqrt{2/m+\epsilon}\right)J+4\right)\cdot4q\le J,
```

not in the form $`(k/b)(\epsilon+\sqrt{2\epsilon}+4/J)\lt1/(2q)`$ displayed in Section 4 of [finite.md](finite.md). The Lean form arises from the way `Setup.sum_f_le` and `Setup.sum_g_le` bound the total cost over the $`J`$ scales, and it is what `Setup.lattice_obstruction` consumes. Both forms serve the same purpose, and the difference affects only the internal proof route: the four final theorems carry no hypotheses.

## Not covered

- The first part of the [transfer theorem](transfer.md), which replaces a finite proper colouring by a measurable one with the same number of colours, and its statements about the closure of $`D`$.
- The bound $`1+k/6`$ of the [plane argument](planar.md) for any $`k`$ lengths with successive ratios at least four.
- The linear bounds of the [sign arguments](PROOF.md) in dimensions four and [three](three.md).

## Check

```bash
(cd lean && lake exe cache get)
out=$(mktemp -d)
python3 scripts/verify_lean_target.py --root Conjectures.BukhRate --out "$out/BukhRate" --require BukhRate.exact_rate --require BukhRate.exists_independent_distances --require BukhRate.exists_colorable_iff
```

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no native computation.
