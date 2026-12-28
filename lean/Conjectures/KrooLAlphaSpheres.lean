import Conjectures.KrooLAlphaSpheres.Vanishing
import Mathlib.NumberTheory.Real.Irrational

/-!
# Homogeneous approximation on `ℓ_α` spheres

For `α > 0` let `lpSphere d α` be the set `|x₁| ^ α + ⋯ + |x_d| ^ α = 1` in `ℝ ^ d`. Let
`limitClass (lpSphere d α)` be the set of uniform limits on it of sums `g n + h n`, `n → ∞`, of real
homogeneous polynomials of degrees `n` and `n + 1`, and let `commonZeros (lpSphere d α)` be the set
of common zeros of these limits.

* `commonZeros_lpSphere`: for every real `α` with `0 < α < 1` and every `d`, the common zeros are
  exactly the points of `lpSphere d α` with `x₁ x₂ ⋯ x_d = 0`.
* `kroo_problem_five`: the case of irrational `α` and `d > 2`. This is Problem 5 of A. Kroó,
  *Homogeneous polynomial approximation on convex and star like domains*, Dolomites Research Notes
  on Approximation 16 (2023), Section 5.
* `pullback_mem_limitClass` (Proposition 1, for all `α > 0`): if `g` is continuous with compact
  support on the open simplex, then `x ↦ g (|x₁| ^ α, …, |x_d| ^ α)`, extended by zero, is a limit.
* `log_norm_eval_le_poisson` (Lemma 2) is in `HalfPlane.lean`, and
  `pair_limit_eq_zero_of_coord_eq_zero`, which contains Proposition 3, is in `Vanishing.lean`.
* `mem_limitClass_lpSphere_iff`: for `0 < α < 1` the limits are exactly the continuous functions on
  `lpSphere d α` that vanish at all points with a zero coordinate.

The proof of Proposition 1 differs from the one in `results/kroo-l-alpha-spheres/PROOF.md`. There
an explicit sequence of polynomials is shown to converge to the given function, by a Riemann sum in
`d - 1` variables. Here sums over one index and an induction on `d` give one limit that is positive
at all points without zero coordinate. The other limits follow from the theorem of Stone and
Weierstrass, since the limits form a closed ideal.
-/

open Filter Topology Set MvPolynomial

namespace KrooLAlphaSpheres

variable {d : ℕ}

lemma dim_pos_of_mem_lpSphere {α : ℝ} {x : Fin d → ℝ} (hx : x ∈ lpSphere d α) : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : ∑ i, |x i| ^ α = 1 := hx
    simp at this
  · exact hd

/-- For every `α > 0`, a common zero of the limits has a zero coordinate. -/
theorem exists_coord_eq_zero_of_mem_commonZeros {α : ℝ} (hα : 0 < α) {x : Fin d → ℝ}
    (hx : x ∈ commonZeros (lpSphere d α)) : ∃ i, x i = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hxS, hx0⟩ := hx
  obtain ⟨h, φ, hh, -, hlim, hpos⟩ := exists_positive_limit hα (dim_pos_of_mem_lpSphere hxS)
  refine (hpos x hxS hne).ne' (hx0 (fun y ↦ φ y) ⟨fun n ↦ if Even n then h ((n + 1) / 2) else 0,
    fun n ↦ if Even n then 0 else h ((n + 1) / 2), fun n ↦ ?_, fun n ↦ ?_, ?_⟩)
  · dsimp only
    split_ifs with hn
    · have := hh ((n + 1) / 2)
      rwa [show 2 * ((n + 1) / 2) = n by obtain ⟨k, rfl⟩ := hn; omega] at this
    · exact isHomogeneous_zero _ _ _
  · dsimp only
    split_ifs with hn
    · exact isHomogeneous_zero _ _ _
    · have := hh ((n + 1) / 2)
      rwa [show 2 * ((n + 1) / 2) = n + 1 by
        obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 hn; omega] at this
  · have h1 : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
      tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (2 * b)).mono fun n hn ↦ by omega
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [h1.eventually (Metric.tendstoUniformlyOn_iff.1 hlim ε hε)] with n hn y
    have h2 := hn y y.2
    split_ifs <;> simpa using h2

/-- For every `α > 0`, a continuous function on `lpSphere d α` that vanishes at all points with a
zero coordinate is a limit. -/
theorem mem_limitClass_of_continuous {α : ℝ} (hα : 0 < α) {f : lpSphere d α → ℝ}
    (hf : Continuous f) (h0 : ∀ x : lpSphere d α, (∃ i, (x : Fin d → ℝ) i = 0) → f x = 0) :
    f ∈ limitClass (lpSphere d α) :=
  (mem_limitClass_iff_of_isCompact (isCompact_lpSphere d hα) f).2
    ⟨hf, fun x hx ↦ h0 x (exists_coord_eq_zero_of_mem_commonZeros hα hx)⟩

/-! ## Proposition 1 -/

/-- The open simplex `θ₁ + ⋯ + θ_d = 1`, `θ_i > 0`. -/
def openSimplex (d : ℕ) : Set (Fin d → ℝ) := {θ | (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1}

/-- The point `(|x₁| ^ α, …, |x_d| ^ α)` of the open simplex, for `x ∈ lpSphere d α` without zero
coordinate. -/
noncomputable def simplexPoint {α : ℝ} (x : lpSphere d α) (hx : ∀ i, (x : Fin d → ℝ) i ≠ 0) :
    openSimplex d :=
  ⟨fun i ↦ |(x : Fin d → ℝ) i| ^ α, fun i ↦ Real.rpow_pos_of_pos (abs_pos.2 (hx i)) _, x.2⟩

open Classical in
/-- The function `x ↦ g (|x₁| ^ α, …, |x_d| ^ α)` on `lpSphere d α`, set equal to zero when some
coordinate of `x` is zero. -/
noncomputable def pullback (α : ℝ) (g : openSimplex d → ℝ) (x : lpSphere d α) : ℝ :=
  if hx : ∀ i, (x : Fin d → ℝ) i ≠ 0 then g (simplexPoint x hx) else 0

lemma continuous_pullback {α : ℝ} (hα : 0 < α) {g : openSimplex d → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) : Continuous (pullback α g) := by
  -- the map to the simplex, as a map to the whole space
  set T : lpSphere d α → Fin d → ℝ := fun x i ↦ |(x : Fin d → ℝ) i| ^ α with hT
  have hTc : Continuous T := continuous_pi fun i ↦
    (Real.continuous_rpow_const hα.le).comp ((continuous_apply i).comp continuous_subtype_val).abs
  set U : Set (lpSphere d α) := {x | ∀ i, (x : Fin d → ℝ) i ≠ 0} with hU
  have hUo : IsOpen U := by
    rw [hU, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  set K : Set (Fin d → ℝ) := Subtype.val '' tsupport g with hK
  have hKc : IsClosed K := (hsupp.isCompact.image continuous_subtype_val).isClosed
  have hzero : ∀ x, T x ∉ K → pullback α g x = 0 := by
    intro x hx
    rw [pullback]
    split_ifs with h
    · exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx ⟨_, hmem, rfl⟩
    · rfl
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · have h1 : ContinuousOn (pullback α g) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h2 : U.domRestrict (pullback α g) = fun y : U ↦ g (simplexPoint y.1 y.2) := by
        funext y
        exact dite_eq_left y.2
      rw [h2]
      exact hg.comp ((hTc.comp continuous_subtype_val).subtype_mk _)
    exact h1.continuousAt (hUo.mem_nhds hx)
  · have h1 : T x ∉ K := by
      rintro ⟨θ, -, hθ⟩
      refine hx fun i hi ↦ (θ.2.1 i).ne' ?_
      rw [hθ, hT]
      simp [hi, hα.ne']
    have h2 : ∀ᶠ y in 𝓝 x, pullback α g y = 0 :=
      ((hTc.tendsto x).eventually (hKc.isOpen_compl.mem_nhds h1)).mono hzero
    exact (continuousAt_const (y := (0 : ℝ))).congr (h2.mono fun y hy ↦ hy.symm)

/-- **Proposition 1.** Let `α > 0` and let `g` be a continuous function with compact support on the
open simplex. Then `x ↦ g (|x₁| ^ α, …, |x_d| ^ α)`, set equal to zero when some coordinate is
zero, is a uniform limit on `lpSphere d α` of sums of homogeneous polynomials of degrees `n` and
`n + 1`. -/
theorem pullback_mem_limitClass {α : ℝ} (hα : 0 < α) {g : openSimplex d → ℝ} (hg : Continuous g)
    (hsupp : HasCompactSupport g) : pullback α g ∈ limitClass (lpSphere d α) :=
  mem_limitClass_of_continuous hα (continuous_pullback hα hg hsupp)
    fun _ ⟨i, hi⟩ ↦ dite_eq_right fun h ↦ h i hi

/-! ## The common zeros -/

/-- **Proposition 3.** Let `0 < α < 1`. A point of `lpSphere d α` with a zero coordinate is a common
zero of all limits. -/
theorem mem_commonZeros_of_coord_eq_zero {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {z : Fin d → ℝ}
    (hz : z ∈ lpSphere d α) {j : Fin d} (hj : z j = 0) : z ∈ commonZeros (lpSphere d α) :=
  ⟨hz, fun _ ⟨_, _, hg, hh, hf⟩ ↦
    pair_limit_eq_zero_of_coord_eq_zero hα hα1 tendsto_id hg hh hf ⟨z, hz⟩ hj⟩

/-- **Main theorem.** For every real `α` with `0 < α < 1` and every `d`, the common zeros of the
limits on `lpSphere d α` are exactly its points with `x₁ x₂ ⋯ x_d = 0`. -/
theorem commonZeros_lpSphere (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    commonZeros (lpSphere d α) = {x | x ∈ lpSphere d α ∧ ∏ i, x i = 0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := exists_coord_eq_zero_of_mem_commonZeros hα hx
    exact ⟨hx.1, Finset.prod_eq_zero (Finset.mem_univ i) hi⟩
  · rintro ⟨hx, h0⟩
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
    exact mem_commonZeros_of_coord_eq_zero hα hα1 hx hi

/-- For `0 < α < 1` the uniform limits on `lpSphere d α` are exactly the continuous functions that
vanish at all points with a zero coordinate. -/
theorem mem_limitClass_lpSphere_iff {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (f : lpSphere d α → ℝ) :
    f ∈ limitClass (lpSphere d α) ↔
      Continuous f ∧ ∀ x : lpSphere d α, (∃ i, (x : Fin d → ℝ) i = 0) → f x = 0 :=
  ⟨fun hf ↦ ⟨continuous_of_mem_limitClass hf, fun x ⟨_, hi⟩ ↦
    (mem_commonZeros_of_coord_eq_zero hα hα1 x.2 hi).2 f hf⟩,
    fun ⟨hc, h0⟩ ↦ mem_limitClass_of_continuous hα hc h0⟩

/-- **Kroó's Problem 5.** The description of the common zeros for irrational `α` in `(0, 1)` and
`d > 2`. -/
theorem kroo_problem_five (d : ℕ) (_hd : 2 < d) (α : ℝ) (_hirr : Irrational α) (hα : 0 < α)
    (hα1 : α < 1) :
    commonZeros (lpSphere d α) = {x | x ∈ lpSphere d α ∧ ∏ i, x i = 0} :=
  commonZeros_lpSphere d hα hα1

/-! ## Further statements -/

/-- Jensen's inequality in a half-plane in exponential form. It has no exceptional cases: it holds
for the zero polynomial and at zeros of `P`. -/
theorem norm_eval_le_exp_poisson (P : Polynomial ℂ) (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    ‖P.eval (x + y * Complex.I : ℂ)‖ ≤ Real.exp (1 / Real.pi *
      ∫ t : ℝ, Real.log ‖P.eval (t : ℂ)‖ * (|y| / ((t - x) ^ 2 + y ^ 2))) := by
  by_cases h0 : P.eval (x + y * Complex.I : ℂ) = 0
  · rw [h0, norm_zero]
    exact (Real.exp_pos _).le
  · have hP : P ≠ 0 := fun h ↦ h0 (by rw [h, Polynomial.eval_zero])
    exact (Real.log_le_iff_le_exp (norm_pos_iff.2 h0)).1 ((log_norm_eval_le_poisson hP x hy).2 h0)

/-- Kroó introduces `Z(K)` as a set such that the limits are exactly the continuous functions that
vanish on it. A closed set with this property is `commonZeros K`. -/
theorem eq_commonZeros_of_forall_iff {K Z : Set (Fin d → ℝ)} (hZc : IsClosed Z) (hZK : Z ⊆ K)
    (hZ : ∀ f : K → ℝ, f ∈ limitClass K ↔
      Continuous f ∧ ∀ x : K, (x : Fin d → ℝ) ∈ Z → f x = 0) : Z = commonZeros K := by
  refine Subset.antisymm (fun x hx ↦ ⟨hZK hx, fun f hf ↦ ((hZ f).1 hf).2 ⟨x, hZK hx⟩ hx⟩) ?_
  rintro x ⟨hxK, hx⟩
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · have h1 := hx (fun _ ↦ 1) ((hZ _).2 ⟨continuous_const, fun _ h ↦ h.elim⟩)
    exact absurd h1 one_ne_zero
  · have h1 := hx (fun y ↦ Metric.infDist (y : Fin d → ℝ) Z) ((hZ _).2
      ⟨(Metric.continuous_infDist_pt Z).comp continuous_subtype_val,
        fun y hy ↦ Metric.infDist_zero_of_mem hy⟩)
    exact (hZc.mem_iff_infDist_zero hne).2 h1

/-- For `0 < α < 1`, uniform limits along any family of degrees that tends to infinity, for example
a subsequence, are already limits along all degrees. -/
theorem mem_limitClass_of_tendstoUniformly {α : ℝ} (hα : 0 < α) (hα1 : α < 1) {ι : Type*}
    {l : Filter ι} [l.NeBot] {N : ι → ℕ} (hN : Tendsto N l atTop)
    {g h : ι → MvPolynomial (Fin d) ℝ} (hg : ∀ i, (g i).IsHomogeneous (N i))
    (hh : ∀ i, (h i).IsHomogeneous (N i + 1)) {f : lpSphere d α → ℝ}
    (hf : TendstoUniformly (fun i (x : lpSphere d α) ↦
      eval (x : Fin d → ℝ) (g i) + eval (x : Fin d → ℝ) (h i)) f l) :
    f ∈ limitClass (lpSphere d α) :=
  (mem_limitClass_lpSphere_iff hα hα1 f).2
    ⟨hf.continuous (Frequently.of_forall fun i ↦
      (restrict (lpSphere d α) (g i)).continuous.add (restrict (lpSphere d α) (h i)).continuous),
      fun z ⟨_, hz⟩ ↦ pair_limit_eq_zero_of_coord_eq_zero hα hα1 hN hg hh hf z hz⟩

/-- The case `d = 2` (Kroó and Totik): the common zeros are the four points `(±1, 0)`, `(0, ±1)`. -/
theorem commonZeros_lpSphere_two {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    commonZeros (lpSphere 2 α) = {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} := by
  have key : ∀ t : ℝ, |t| ^ α = 1 ↔ t = 1 ∨ t = -1 := fun t ↦ by
    rw [← abs_eq zero_le_one, ← Real.rpow_left_inj (abs_nonneg t) zero_le_one hα.ne',
      Real.one_rpow]
  have h0 : (0 : ℝ) ^ α = 0 := Real.zero_rpow hα.ne'
  rw [commonZeros_lpSphere 2 hα hα1]
  ext x
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = ![a, b] := ⟨x 0, x 1, by ext i; fin_cases i <;> rfl⟩
  have hv : ∀ c e : ℝ, ![a, b] = ![c, e] ↔ a = c ∧ b = e := fun c e ↦ by simp
  simp only [lpSphere, mem_ofPred_eq, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_insert_iff, mem_singleton_iff, hv, mul_eq_zero]
  constructor
  · rintro ⟨h, rfl | rfl⟩
    · rw [abs_zero, h0, zero_add, key] at h
      tauto
    · rw [abs_zero, h0, add_zero, key] at h
      tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [h0]

end KrooLAlphaSpheres
