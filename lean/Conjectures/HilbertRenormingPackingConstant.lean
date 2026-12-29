import Conjectures.HilbertRenormingPackingConstant.Theorem1
import Conjectures.HilbertRenormingPackingConstant.Bessel
import Conjectures.HilbertRenormingPackingConstant.Density
import Conjectures.HilbertRenormingPackingConstant.L2Split
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Bessel

/-!
# A norm on Hilbert space with packing and covering constant above `√2`

Formalization of `results/hilbert-renorming-packing-constant` (answering Problem 7.4 of
De Bernardi, Russo, Sezgek and Somaglia, arXiv:2602.12934v2).

* `theorem1`: for finite-dimensional `Y` and infinite-dimensional `H`,
  `γ(Y) > √2 → γ(Y ⊕∞ H) > √2` (unconditional).
* `sqrt_two_le_gamma_prod`: `γ(Y ⊕∞ H) ≥ √2` (unconditional).
* `gamma_prod_eq_sqrt_two`, `sqrt_two_lt_gamma_prod_iff`: the converse direction, assuming
  Swanepoel's theorem `γ(H) ≤ √2` as an explicit hypothesis.
* `corollary2`, `corollary2_lp`, `corollary2_l2`: `γ(ℓ₂^400 ⊕∞ H) > √2`, and `γ > √2` for
  `ℓ₂(κ)` with the norm `max(|x'|₂, |x''|₂)`, assuming Levenshtein's packing bound
  (`LevenshteinBound`) as an explicit hypothesis. The Bessel-zero estimate `j_200 < 423/2`, the
  numerical inequality and the volume argument are proved.
* `eventually_rpow_le_gamma_euclidean`, `eventually_gamma_euclidean_gt`: `γ(ℓ₂ⁿ) ≥ 2^{0.599-ε}`
  and `γ(ℓ₂ⁿ) > 1.51` for all large `n`, assuming the Kabatiansky–Levenshtein bound
  (`KabatianskyLevenshteinBound`).
* `theorem1_uniform`: the gain over `√2` in Theorem 1 depends only on `Y` (Remark 3);
  `gamma_prod_le_gamma_euclidean`: its largest possible value for `ℓ₂ⁿ`, given Swanepoel's theorem.
* `norm_toMaxNorm_equiv`: Remark 4.
* `problem_7_4`: the answer to Problem 7.4, assuming `LevenshteinBound`.
-/

namespace HilbertRenormingPackingConstant

open Filter
open scoped Nat

/-! ### Published theorems used as hypotheses -/

/-- **Levenshtein's bound** (1979; Cohn–Elkies 2003, Proposition 6.1) in even dimension
`n = 2ν`: every packing of unit balls in `ℝⁿ` has upper density at most
`j_ν^n / ((ν!)² 4ⁿ)`, where `j_ν` is the smallest positive zero of the Bessel function `J_ν`. -/
def LevenshteinBound : Prop :=
  ∀ ν : ℕ, 0 < ν → ∀ C : Set (EuclideanSpace ℝ (Fin (2 * ν))), IsSep C →
    PackingDensityLE C (besselZero ν ^ (2 * ν) / (((ν ! : ℕ) : ℝ) ^ 2 * 4 ^ (2 * ν)))

/-- **Kabatiansky–Levenshtein** (1978), in the weakened form `δ_n ≤ 2^{-(0.599 - ε) n}` for every
`ε > 0` and all large `n` (the theorem gives the exponent `0.5990… + o(1)`). -/
def KabatianskyLevenshteinBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ C : Set (EuclideanSpace ℝ (Fin n)), IsSep C →
    PackingDensityLE C ((2 : ℝ) ^ (-((0.599 - ε) * n)))

/-! ### Section 2: `γ(ℓ₂^400) > √2` -/

set_option exponentiation.threshold 1000 in
/-- Section 2: Levenshtein's bound gives `γ(ℓ₂^400) > √2`. -/
theorem sqrt_two_lt_gamma_euclidean_400 (hL : LevenshteinBound) :
    Real.sqrt 2 < gamma (EuclideanSpace ℝ (Fin 400)) := by
  set B := besselZero 200 ^ 400 / (((200 ! : ℕ) : ℝ) ^ 2 * 4 ^ 400) with hB
  have hBlt : B < 1 / 2 ^ 200 := by rw [hB]; exact_mod_cast levenshtein_bound_lt
  set B' := max B (1 / 2 ^ 201) with hB'
  have hB'0 : 0 < B' := lt_max_of_lt_right (by positivity)
  have hB'lt : B' < 1 / 2 ^ 200 := max_lt hBlt (by norm_num)
  have hdens : ∀ C : Set (EuclideanSpace ℝ (Fin 400)), IsSep C → PackingDensityLE C B' := by
    intro C hC ε hε
    have := hL 200 (by norm_num) C hC ε hε
    filter_upwards [this] with S hS
    have : B ≤ B' := le_max_left _ _
    rw [hB] at this
    linarith
  have h := density_le_gamma (n := 400) (by norm_num) hB'0 hdens
  refine lt_of_lt_of_le ?_ h
  -- `√2 < (1/B')^(1/400)` since `(√2)^400 = 2^200 < 1/B'`
  have hc0 : 0 ≤ (1 / B') ^ (1 / ((400 : ℕ) : ℝ)) := by positivity
  have hcn : ((1 / B') ^ (1 / ((400 : ℕ) : ℝ))) ^ 400 = 1 / B' := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel (by norm_num),
      Real.rpow_one]
  have hs : Real.sqrt 2 ^ 400 = 2 ^ 200 := by
    rw [show 400 = 2 * 200 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
  have : Real.sqrt 2 ^ 400 < ((1 / B') ^ (1 / ((400 : ℕ) : ℝ))) ^ 400 := by
    rw [hs, hcn, lt_div_iff₀ hB'0]
    rw [lt_div_iff₀ (by positivity)] at hB'lt
    linarith
  exact (pow_lt_pow_iff_left₀ (Real.sqrt_nonneg 2) hc0 (by norm_num)).1 this

/-- Section 2: the Kabatiansky–Levenshtein bound gives, for every `ε > 0`,
`γ(ℓ₂ⁿ) ≥ 2^{0.599 - ε}` for all large `n`; that is, `liminf γ(ℓ₂ⁿ) ≥ 2^{0.599}`. -/
theorem eventually_rpow_le_gamma_euclidean (hKL : KabatianskyLevenshteinBound) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, (2 : ℝ) ^ (0.599 - ε) ≤ gamma (EuclideanSpace ℝ (Fin n)) := by
  filter_upwards [hKL ε hε, eventually_gt_atTop 0] with n hn hn0
  have h := density_le_gamma hn0 (by positivity) hn
  have hpow : (1 / (2 : ℝ) ^ (-((0.599 - ε) * (n : ℝ)))) ^ (1 / (n : ℝ)) =
      (2 : ℝ) ^ (0.599 - ε) := by
    rw [one_div, ← Real.rpow_neg (by norm_num), neg_neg, ← Real.rpow_mul (by norm_num)]
    congr 1
    field_simp
  rwa [hpow] at h

set_option exponentiation.threshold 1100 in
/-- `2^{0.598} > 1.51`, checked as `151^1000 < 2^598 · 100^1000` by the kernel. -/
theorem one_point_five_one_lt_rpow : (1.51 : ℝ) < (2 : ℝ) ^ (0.599 - 1 / 1000 : ℝ) := by
  have hnum : (151 : ℕ) ^ 1000 < 2 ^ 598 * 100 ^ 1000 := by decide +kernel
  have h1 : (1.51 : ℝ) ^ (1000 : ℕ) < 2 ^ (598 : ℕ) := by
    have : (((151 : ℕ) ^ 1000 : ℕ) : ℝ) < ((2 ^ 598 * 100 ^ 1000 : ℕ) : ℝ) := Nat.cast_lt.2 hnum
    simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at this
    rw [show (1.51 : ℝ) = 151 / 100 by norm_num, div_pow, div_lt_iff₀ (by positivity)]
    exact this
  have h2 : ((2 : ℝ) ^ (0.599 - 1 / 1000 : ℝ)) ^ (1000 : ℕ) = 2 ^ (598 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h2] at h1
  exact (pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).1 h1

/-- Section 2: the Kabatiansky–Levenshtein bound gives `γ(ℓ₂ⁿ) > 1.51` for all large `n`
(in particular `γ(ℓ₂ⁿ) > √2`). -/
theorem eventually_gamma_euclidean_gt (hKL : KabatianskyLevenshteinBound) :
    ∀ᶠ n in atTop, (1.51 : ℝ) < gamma (EuclideanSpace ℝ (Fin n)) := by
  filter_upwards [eventually_rpow_le_gamma_euclidean hKL (ε := 1 / 1000) (by norm_num)] with n hn
  exact one_point_five_one_lt_rpow.trans_le hn

/-! ### Theorem 1, its converse, and Corollary 2 -/

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `γ(Y) ≤ √2`, then `γ(Y ⊕∞ H) = √2`, assuming Swanepoel's theorem `γ(H) ≤ √2`. -/
theorem gamma_prod_eq_sqrt_two (hH : ¬ FiniteDimensional ℝ H)
    (hSw : gamma H ≤ Real.sqrt 2) (hY : gamma Y ≤ Real.sqrt 2) :
    gamma (Y × H) = Real.sqrt 2 :=
  le_antisymm (gamma_prod_le.trans (max_le hY hSw)) (sqrt_two_le_gamma_prod hH)

/-- Theorem 1 gives the exact condition: `γ(Y ⊕∞ H) > √2` if and only if `γ(Y) > √2`
(the direction `←` is unconditional; `→` uses Swanepoel's theorem `γ(H) ≤ √2`). -/
theorem sqrt_two_lt_gamma_prod_iff (hH : ¬ FiniteDimensional ℝ H)
    (hSw : gamma H ≤ Real.sqrt 2) :
    Real.sqrt 2 < gamma (Y × H) ↔ Real.sqrt 2 < gamma Y := by
  refine ⟨fun h => ?_, theorem1 hH⟩
  by_contra hY
  push Not at hY
  rw [gamma_prod_eq_sqrt_two hH hSw hY] at h
  exact lt_irrefl _ h

/-- **Corollary 2.** Assuming Levenshtein's bound, `γ(ℓ₂^400 ⊕∞ H) > √2` for every
infinite-dimensional real inner product space `H`. For `H = ℓ₂(κ ∖ S)` with `#S = 400` this is
`ℓ₂(κ)` with the norm `max(|x'|₂, |x''|₂)`. -/
theorem corollary2 (hL : LevenshteinBound) (hH : ¬ FiniteDimensional ℝ H) :
    Real.sqrt 2 < gamma (EuclideanSpace ℝ (Fin 400) × H) :=
  theorem1 hH (sqrt_two_lt_gamma_euclidean_400 hL)

omit [InnerProductSpace ℝ H] in
/-- **Remark 3** (upper bound): if `γ(H) ≤ √2` (Swanepoel's theorem when `H` is an
infinite-dimensional Hilbert space) and `γ(ℓ₂ⁿ) > √2`, then products of packings give
`γ(ℓ₂ⁿ ⊕∞ H) ≤ γ(ℓ₂ⁿ)`. -/
theorem gamma_prod_le_gamma_euclidean {n : ℕ} (hSw : gamma H ≤ Real.sqrt 2)
    (h : Real.sqrt 2 < gamma (EuclideanSpace ℝ (Fin n))) :
    gamma (EuclideanSpace ℝ (Fin n) × H) ≤ gamma (EuclideanSpace ℝ (Fin n)) :=
  gamma_prod_le.trans (max_le le_rfl (hSw.trans h.le))

/-- **Corollary 2 on `ℓ₂(κ)`.** Let `κ` be infinite and `S` a set of `400` coordinates. Assuming
Levenshtein's bound, `ℓ₂(κ)` with the equivalent norm `max(|x'|₂, |x''|₂)` (`MaxNormL2 S`, see
`norm_toMaxNorm` and `norm_toMaxNorm_equiv`) has `γ > √2`. For `κ = ℕ` this answers
Problem 7.4 of De Bernardi, Russo, Sezgek and Somaglia in the positive. -/
theorem corollary2_lp {κ : Type*} [Infinite κ] (S : Finset κ) (hS : S.card = 400)
    (hL : LevenshteinBound) : Real.sqrt 2 < gamma (MaxNormL2 S) := by
  rw [← gamma_eq_of_addEquiv (maxNormEquiv S) (norm_maxNormEquiv S)]
  have : Infinite (Compl S) := (S.finite_toSet.infinite_compl).to_subtype
  refine theorem1 not_finiteDimensional_lp ?_
  let e : EuclideanSpace ℝ S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 400) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Finset.equivFinOfCardEq hS)
  rw [← gamma_eq_of_addEquiv e.toLinearEquiv.toAddEquiv (fun x => e.norm_map x)]
  exact sqrt_two_lt_gamma_euclidean_400 hL

/-- **Corollary 2 for `ℓ₂ = ℓ²(ℕ)`** with the first `400` coordinates. -/
theorem corollary2_l2 (hL : LevenshteinBound) :
    Real.sqrt 2 < gamma (MaxNormL2 (Finset.range 400)) :=
  corollary2_lp (Finset.range 400) (Finset.card_range 400) hL

/-! ### Additions from review -/

/-- The real power series `besselJ ν` is Mathlib's Bessel function `Complex.besselJ` of integer
order at real arguments. -/
theorem besselJ_eq_complex (ν : ℕ) (x : ℝ) :
    ((besselJ ν x : ℝ) : ℂ) = Complex.besselJ (ν : ℂ) (x : ℂ) := by
  have hsum : ∀ w : ℂ, Complex.regularizedHGFun 0 {(ν : ℂ) + 1} w =
      ∑' k : ℕ, Complex.regularizedHGFunCoeff 0 {(ν : ℂ) + 1} k * w ^ k := fun w => by
    rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
      ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalarsSum_eq_tsum]
    simp only [smul_eq_mul]
  rw [Complex.besselJ_def]
  simp only [hsum, Complex.cpow_natCast]
  rw [besselJ, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hG : Complex.Gamma ((ν : ℂ) + 1 + k) = (((k + ν)! : ℕ) : ℂ) := by
    rw [← Complex.Gamma_nat_eq_factorial]
    congr 1
    push_cast; ring
  simp only [Complex.regularizedHGFunCoeff, besselCoeff, Multiset.map_zero, Multiset.prod_zero,
    Multiset.map_singleton, Multiset.prod_singleton, hG]
  push_cast
  rw [neg_pow (((x : ℂ) / 2) ^ 2) k, pow_add, pow_mul]
  ring

/-- `J_200` is positive on `(0, 2]`. -/
theorem besselJ_200_pos {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) : 0 < besselJ 200 x := by
  have hx : 0 ≤ x := hx0.le
  rw [besselJ_split 200 0 hx]
  simp only [Finset.range_zero, Finset.sum_empty, pow_zero, one_mul, zero_add, add_zero]
  have hle : ∀ i : ℕ, (x / 2) ^ 2 / (((i : ℝ) + 1) * ((i : ℝ) + 1 + (200 : ℕ))) ≤ 1 / 2 := by
    intro i
    have h1 : (x / 2) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_nonneg hi hi]
  have hstep : ∀ i, besselCoeff 200 (i + 1) x ≤ besselCoeff 200 i x * (1 / 2) := fun i => by
    rw [besselCoeff_succ]
    exact mul_le_mul_of_nonneg_left (hle i) (besselCoeff_nonneg _ _ hx)
  have hanti : Antitone fun i => besselCoeff 200 i x := antitone_nat_of_succ_le fun i => by
    have := hstep i
    have := besselCoeff_nonneg 200 i hx
    linarith
  obtain ⟨-, h2, -⟩ := alternating_tail_bounds hanti (summable_besselCoeff 200 hx)
    fun i => besselCoeff_nonneg _ _ hx
  have h0 : 0 < besselCoeff 200 0 x := by unfold besselCoeff; positivity
  have := hstep 0
  simp only [zero_add] at this
  exact lt_of_lt_of_le (by linarith) h2

/-- `besselZero 200` is the least positive zero of `J_200`: the infimum in the definition is
attained and positive. -/
theorem besselZero_200_isLeast :
    IsLeast {x : ℝ | 0 < x ∧ besselJ 200 x = 0} (besselZero 200) := by
  have hZ : {x : ℝ | 0 < x ∧ besselJ 200 x = 0} ⊆ Set.Ici 2 := fun x hx => by
    by_contra h
    exact (besselJ_200_pos hx.1 (not_le.1 h).le).ne' hx.2
  have hne : {x : ℝ | 0 < x ∧ besselJ 200 x = 0}.Nonempty := by
    have hcont : ContinuousOn (besselJ 200) (Set.Icc 2 (423 / 2)) :=
      (continuousOn_besselJ 200 (q := 423 / 2) (by norm_num)).mono
        (Set.Icc_subset_Icc (by norm_num) le_rfl)
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc' (by norm_num) hcont
      ⟨besselJ_q_neg.le, besselJ_two_pos.le⟩
    exact ⟨x, by linarith [hx.1], hx0⟩
  have hbdd : BddBelow {x : ℝ | 0 < x ∧ besselJ 200 x = 0} := ⟨0, fun _ hx => hx.1.le⟩
  have hcl : IsClosed {x : ℝ | 0 < x ∧ besselJ 200 x = 0} := by
    have hcont : Continuous (besselJ 200) := by
      have h : Continuous fun x : ℝ => Complex.besselJ ((200 : ℕ) : ℂ) (x : ℂ) := by
        refine continuous_iff_continuousAt.2 fun x => ?_
        exact (Complex.analyticAt_besselJ_int ((200 : ℕ) : ℤ) (x : ℂ)).continuousAt.comp
          Complex.continuous_ofReal.continuousAt
      refine (Complex.continuous_re.comp h).congr fun x => ?_
      simp only [Function.comp_apply, ← besselJ_eq_complex, Complex.ofReal_re]
    have : {x : ℝ | 0 < x ∧ besselJ 200 x = 0} = Set.Ici 2 ∩ besselJ 200 ⁻¹' {0} := by
      ext x
      exact ⟨fun h => ⟨hZ h, h.2⟩, fun h => ⟨lt_of_lt_of_le two_pos h.1, h.2⟩⟩
    rw [this]
    exact isClosed_Ici.inter (isClosed_singleton.preimage hcont)
  exact ⟨hcl.csInf_mem hne hbdd, fun x hx => csInf_le hbdd hx⟩

noncomputable instance {κ : Type*} (S : Finset κ) : Module ℝ (MaxNormL2 S) :=
  inferInstanceAs (Module ℝ (lp (fun _ : κ => ℝ) 2))

/-- `max(|x'|₂, |x''|₂)` is homogeneous, so `MaxNormL2 S` is a real normed space. -/
noncomputable instance {κ : Type*} (S : Finset κ) : NormedSpace ℝ (MaxNormL2 S) where
  norm_smul_le c x := by
    have h : splitHom S (c • (show lp (fun _ : κ => ℝ) 2 from x)) = c • splitHom S x := by
      refine Prod.ext ?_ ?_
      · ext i; rfl
      · ext i; rfl
    change ‖splitHom S (c • (show lp (fun _ : κ => ℝ) 2 from x))‖ ≤ ‖c‖ * ‖splitHom S x‖
    rw [h, norm_smul]

/-- The identity is a linear isomorphism between `ℓ₂(κ)` and `MaxNormL2 S`. -/
noncomputable def toMaxNormLinear {κ : Type*} (S : Finset κ) :
    lp (fun _ : κ => ℝ) 2 ≃ₗ[ℝ] MaxNormL2 S :=
  { toMaxNorm S with map_smul' := fun _ _ => rfl }

/-- Corollary 2 for any number `n` of coordinates with `γ(ℓ₂ⁿ) > √2`, without further
hypotheses. -/
theorem corollary2_lp_of_gamma {κ : Type*} [Infinite κ] {n : ℕ} (S : Finset κ) (hS : S.card = n)
    (hn : Real.sqrt 2 < gamma (EuclideanSpace ℝ (Fin n))) :
    Real.sqrt 2 < gamma (MaxNormL2 S) := by
  rw [← gamma_eq_of_addEquiv (maxNormEquiv S) (norm_maxNormEquiv S)]
  have : Infinite (Compl S) := (S.finite_toSet.infinite_compl).to_subtype
  refine theorem1 not_finiteDimensional_lp ?_
  let e : EuclideanSpace ℝ S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Finset.equivFinOfCardEq hS)
  rwa [← gamma_eq_of_addEquiv e.toLinearEquiv.toAddEquiv (fun x => e.norm_map x)]

universe u in
/-- **Corollary 2 for all large `n`**, assuming the Kabatiansky–Levenshtein bound. The threshold
does not depend on `κ` or on the choice of the `n` coordinates. -/
theorem corollary2_lp_eventually (hKL : KabatianskyLevenshteinBound) :
    ∀ᶠ n in atTop, ∀ (κ : Type u) [Infinite κ] (S : Finset κ), S.card = n →
      Real.sqrt 2 < gamma (MaxNormL2 S) := by
  filter_upwards [eventually_gamma_euclidean_gt hKL] with n hn κ _ S hS
  refine corollary2_lp_of_gamma S hS (lt_trans ?_ hn)
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- **Problem 7.4**, assuming Levenshtein's bound: some norm `N` on the vector space `ℓ₂`,
equivalent to the Hilbert norm, has packing and covering constant above `√2`. The space with
the new norm is given as a normed space `X` with a linear bijection from `ℓ₂`. -/
theorem problem_7_4 (hL : LevenshteinBound) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (e : lp (fun _ : ℕ => ℝ) 2 ≃ₗ[ℝ] X),
      (∀ x, ‖x‖ / Real.sqrt 2 ≤ ‖e x‖ ∧ ‖e x‖ ≤ ‖x‖) ∧ Real.sqrt 2 < gamma X :=
  ⟨MaxNormL2 (Finset.range 400), inferInstance, inferInstance, toMaxNormLinear _,
    fun x => norm_toMaxNorm_equiv _ x, corollary2_l2 hL⟩

end HilbertRenormingPackingConstant
