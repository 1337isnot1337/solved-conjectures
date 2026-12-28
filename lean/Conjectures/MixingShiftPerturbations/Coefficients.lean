import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.ComputeDegree
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The coefficient estimate behind one stage

The written proof identifies the vectors `u_m` of one stage with the binomial polynomials
`t.choose m`. Under this identification the identity plus the shift is the translation
`t ↦ t + 1`. This file works with the coefficients in the binomial basis only. No vectors and no
weights occur here, so the waiting time cannot depend on them.

For a coefficient sequence `γ` the `n`-th power of the translation has the coefficients
`∑ i ∈ range (n + 1), n.choose i * γ (j + i)`.
-/

open Finset Filter Topology Polynomial fwdDiff

namespace MixingShiftPerturbations

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The binomial polynomial `t (t - 1) ⋯ (t - m + 1) / m!`. -/
noncomputable def binPoly (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : 𝕜[X] :=
  C ((m.factorial : 𝕜)⁻¹) * descPochhammer 𝕜 m

lemma binPoly_eval (m : ℕ) (x : 𝕜) :
    (binPoly 𝕜 m).eval x = (m.factorial : 𝕜)⁻¹ * ∏ i ∈ range m, (x - i) := by
  simp [binPoly, descPochhammer_eval_eq_prod_range]

lemma binPoly_eval_natCast (m t : ℕ) : (binPoly 𝕜 m).eval (t : 𝕜) = (t.choose m : 𝕜) := by
  have h : (m.factorial : 𝕜) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [binPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀ h]

lemma binPoly_natDegree_le (m : ℕ) : (binPoly 𝕜 m).natDegree ≤ m :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree 𝕜 m).le

lemma tendsto_inv_natCast : Tendsto (fun n : ℕ ↦ ((n : 𝕜))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat

/-- A binomial polynomial of degree `m < D` at a point `t + s n` is `o(n ^ D)`. -/
lemma tendsto_binPoly_div (m D : ℕ) (hm : m < D) (s t : 𝕜) :
    Tendsto (fun n : ℕ ↦ ((n : 𝕜)⁻¹) ^ D * (binPoly 𝕜 m).eval (t + s * n)) atTop (𝓝 0) := by
  have h0 := tendsto_inv_natCast (𝕜 := 𝕜)
  have hf : ∀ i ∈ range m,
      Tendsto (fun n : ℕ ↦ (n : 𝕜)⁻¹ * (t + s * n - i)) atTop (𝓝 s) := by
    intro i _
    have h : Tendsto (fun n : ℕ ↦ (n : 𝕜)⁻¹ * (t - i) + s) atTop (𝓝 (0 * (t - i) + s)) :=
      (h0.mul_const _).add_const s
    rw [zero_mul, zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : 𝕜) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have hp := tendsto_finsetProd (range m) hf
  have hq := (((h0.pow (D - m)).mul_const ((m.factorial : 𝕜)⁻¹)).mul hp)
  rw [zero_pow (by omega), zero_mul, zero_mul] at hq
  refine hq.congr fun n ↦ ?_
  rw [binPoly_eval, prod_mul_distrib, prod_const, card_range]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [show m + r + 1 - m = r + 1 by omega, show m + r + 1 = (r + 1) + m by omega, pow_add _ (r + 1)]
  ring

/-- Iterated differences at a moving base point converge if all values do. -/
lemma tendsto_fwdDiff (P : ℕ → 𝕜[X]) (y : ℕ → 𝕜) (L : ℕ → 𝕜) (j : ℕ)
    (h : ∀ t : ℕ, Tendsto (fun n ↦ (P n).eval ((t : 𝕜) + y n)) atTop (𝓝 (L t))) :
    Tendsto (fun n ↦ Δ_[(1 : 𝕜)]^[j] (P n).eval (y n)) atTop (𝓝 (Δ_[1]^[j] L 0)) := by
  simp only [fwdDiff_iter_eq_sum_shift]
  refine tendsto_finsetSum _ fun t _ ↦ ?_
  have := (h t).const_smul ((-1 : ℤ) ^ (j - t) * (j.choose t : ℤ))
  simpa [add_comm] using this

lemma sum_choose_fwdDiff (P : 𝕜[X]) (n j : ℕ) :
    ∑ i ∈ range (n + 1), (n.choose i : 𝕜) * Δ_[(1 : 𝕜)]^[j + i] P.eval 0 =
      Δ_[(1 : 𝕜)]^[j] P.eval (n : 𝕜) := by
  have h := shift_eq_sum_fwdDiff_iter (1 : 𝕜) (Δ_[(1 : 𝕜)]^[j] P.eval) n 0
  rw [zero_add, nsmul_one] at h
  rw [h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul, add_comm j i, Function.iterate_add_apply]

/-- The first summand of the interpolating polynomial, for one basis polynomial. -/
lemma exists_left_coeffs (d m : ℕ) (hm : m ≤ d) :
    ∃ a : ℕ → ℕ → 𝕜, (∀ n j, 2 * d + 2 ≤ j → a n j = 0) ∧
      (∀ j, Tendsto (fun n ↦ a n j) atTop (𝓝 (if j = m then 1 else 0))) ∧
      ∀ j, Tendsto (fun n ↦ ∑ i ∈ range (n + 1), (n.choose i : 𝕜) * a n (j + i)) atTop (𝓝 0) := by
  let P : ℕ → 𝕜[X] := fun n ↦ (1 - C ((n : 𝕜)⁻¹) * X) ^ (d + 1) * binPoly 𝕜 m
  refine ⟨fun n j ↦ Δ_[(1 : 𝕜)]^[j] (P n).eval 0, fun n j hj ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hdeg : (P n).natDegree < j := by
      have h1 : (1 - C ((n : 𝕜)⁻¹) * X : 𝕜[X]).natDegree ≤ 1 := by compute_degree
      have h2 := natDegree_pow_le_of_le (d + 1) h1
      have h3 := natDegree_mul_le_of_le h2 (binPoly_natDegree_le (𝕜 := 𝕜) m)
      have h4 : (P n).natDegree ≤ (d + 1) * 1 + m := h3
      omega
    simp only
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]
  · rw [← fwdDiff_iter_choose_zero (R := 𝕜) m j]
    refine tendsto_fwdDiff P (fun _ ↦ 0) (fun x ↦ (x.choose m : 𝕜)) j fun t ↦ ?_
    have h := (((tendsto_inv_natCast (𝕜 := 𝕜)).mul_const (t : 𝕜)).const_sub 1).pow (d + 1)
    have h' := h.mul_const (t.choose m : 𝕜)
    simpa [P, binPoly_eval_natCast] using h'
  · simp only [sum_choose_fwdDiff]
    have h0 : Δ_[1]^[j] (fun _ : ℕ ↦ (0 : 𝕜)) 0 = 0 := by simp [fwdDiff_iter_eq_sum_shift]
    rw [← h0]
    refine tendsto_fwdDiff P (fun n ↦ (n : 𝕜)) (fun _ ↦ 0) j fun t ↦ ?_
    have h := (tendsto_binPoly_div m (d + 1) (by omega) (1 : 𝕜) t).const_mul ((-(t : 𝕜)) ^ (d + 1))
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : 𝕜) ≠ 0 := by exact_mod_cast hn.ne'
    have : (1 - (n : 𝕜)⁻¹ * (t + n)) = -(t : 𝕜) * (n : 𝕜)⁻¹ := by field_simp; ring
    simp only [P, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X, this, one_mul, mul_pow]
    ring

/-- The second summand of the interpolating polynomial, for one basis polynomial. -/
lemma exists_right_coeffs (d m : ℕ) (hm : m ≤ d) :
    ∃ b : ℕ → ℕ → 𝕜, (∀ n j, 2 * d + 2 ≤ j → b n j = 0) ∧
      (∀ j, Tendsto (fun n ↦ b n j) atTop (𝓝 0)) ∧
      ∀ j, Tendsto (fun n ↦ ∑ i ∈ range (n + 1), (n.choose i : 𝕜) * b n (j + i)) atTop
        (𝓝 (if j = m then 1 else 0)) := by
  let P : ℕ → 𝕜[X] := fun n ↦
    (C ((n : 𝕜)⁻¹) * X) ^ (d + 1) * (binPoly 𝕜 m).comp (X - C (n : 𝕜))
  refine ⟨fun n j ↦ Δ_[(1 : 𝕜)]^[j] (P n).eval 0, fun n j hj ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hdeg : (P n).natDegree < j := by
      have h1 : (C ((n : 𝕜)⁻¹) * X : 𝕜[X]).natDegree ≤ 1 := by compute_degree
      have h2 := natDegree_pow_le_of_le (d + 1) h1
      have h5 : ((binPoly 𝕜 m).comp (X - C (n : 𝕜))).natDegree ≤ m := by
        rw [natDegree_comp, natDegree_X_sub_C, mul_one]
        exact binPoly_natDegree_le m
      have h4 : (P n).natDegree ≤ (d + 1) * 1 + m := natDegree_mul_le_of_le h2 h5
      omega
    simp only
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg, Pi.zero_apply]
  · have h0 : Δ_[1]^[j] (fun _ : ℕ ↦ (0 : 𝕜)) 0 = 0 := by simp [fwdDiff_iter_eq_sum_shift]
    refine Eq.mp (congrArg (fun y ↦ Tendsto (fun n ↦ Δ_[(1 : 𝕜)]^[j] (P n).eval 0) atTop (𝓝 y)) h0)
      (tendsto_fwdDiff P (fun _ ↦ 0) (fun _ ↦ 0) j fun t ↦ ?_)
    have h := (tendsto_binPoly_div m (d + 1) (by omega) (-1 : 𝕜) t).const_mul ((t : 𝕜) ^ (d + 1))
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    simp only [P, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_comp, mul_pow, add_zero]
    rw [show (t : 𝕜) + -1 * n = t - n by ring]
    ring
  · simp only [sum_choose_fwdDiff]
    rw [← fwdDiff_iter_choose_zero (R := 𝕜) m j]
    refine tendsto_fwdDiff P (fun n ↦ (n : 𝕜)) (fun x ↦ (x.choose m : 𝕜)) j fun t ↦ ?_
    have h := (((tendsto_inv_natCast (𝕜 := 𝕜)).mul_const (t : 𝕜)).add_const 1).pow (d + 1)
    have h' := h.mul_const (t.choose m : 𝕜)
    rw [zero_mul, zero_add, one_pow, one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : 𝕜) ≠ 0 := by exact_mod_cast hn.ne'
    have : (n : 𝕜)⁻¹ * (t + n) = (n : 𝕜)⁻¹ * t + 1 := by field_simp
    simp only [P, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_comp, this,
      add_sub_cancel_right, binPoly_eval_natCast]

/-- **Coefficient estimate.** For all large `n`, any two coefficient sequences `α`, `β` of degree
at most `d` and size at most `R` are joined by a sequence `γ` of degree at most `2 d + 1`: it is
within `η` of `α`, and its `n`-th translate is within `η` of `β`. -/
theorem exists_joining_coeffs (d : ℕ) (R η : ℝ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ α β : ℕ → 𝕜, (∀ m, ‖α m‖ ≤ R) → (∀ m, ‖β m‖ ≤ R) →
      (∀ m, d < m → α m = 0) → (∀ m, d < m → β m = 0) →
      ∃ γ : ℕ → 𝕜, (∀ j, 2 * d + 2 ≤ j → γ j = 0) ∧ (∀ j, ‖γ j - α j‖ ≤ η) ∧
        ∀ j, ‖∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i) - β j‖ ≤ η := by
  have hl := fun m : ℕ ↦ fun hm : m ≤ d ↦ exists_left_coeffs (𝕜 := 𝕜) d m hm
  have hr := fun m : ℕ ↦ fun hm : m ≤ d ↦ exists_right_coeffs (𝕜 := 𝕜) d m hm
  choose! a ha0 ha hSa using hl
  choose! b hb0 hb hSb using hr
  let δ : ℕ → ℕ → 𝕜 := fun j m ↦ if j = m then 1 else 0
  let S : (ℕ → 𝕜) → ℕ → ℕ → 𝕜 := fun γ n j ↦ ∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i)
  -- total errors tend to zero
  have hE1 : ∀ j, Tendsto (fun n ↦ ∑ m ∈ range (d + 1),
      R * (‖a m n j - δ j m‖ + ‖b m n j‖)) atTop (𝓝 0) := by
    intro j
    rw [show (0 : ℝ) = ∑ m ∈ range (d + 1), R * (‖(δ j m - δ j m : 𝕜)‖ + ‖(0 : 𝕜)‖) by simp]
    refine tendsto_finsetSum _ fun m hm ↦ ?_
    have hm' : m ≤ d := by simpa [Nat.lt_succ_iff] using hm
    exact (((ha m hm' j).sub_const _).norm.add (hb m hm' j).norm).const_mul R
  have hE2 : ∀ j, Tendsto (fun n ↦ ∑ m ∈ range (d + 1),
      R * (‖S (a m n) n j‖ + ‖S (b m n) n j - δ j m‖)) atTop (𝓝 0) := by
    intro j
    rw [show (0 : ℝ) = ∑ m ∈ range (d + 1), R * (‖(0 : 𝕜)‖ + ‖(δ j m - δ j m : 𝕜)‖) by simp]
    refine tendsto_finsetSum _ fun m hm ↦ ?_
    have hm' : m ≤ d := by simpa [Nat.lt_succ_iff] using hm
    exact ((hSa m hm' j).norm.add ((hSb m hm' j).sub_const _).norm).const_mul R
  have hev : ∀ᶠ n in atTop, ∀ j ∈ range (2 * d + 2),
      (∑ m ∈ range (d + 1), R * (‖a m n j - δ j m‖ + ‖b m n j‖) < η) ∧
      ∑ m ∈ range (d + 1), R * (‖S (a m n) n j‖ + ‖S (b m n) n j - δ j m‖) < η := by
    rw [eventually_all_finset]
    exact fun j _ ↦ ((hE1 j).eventually_lt_const hη).and ((hE2 j).eventually_lt_const hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn α β hα hβ hα0 hβ0 ↦ ?_⟩
  have hexp : ∀ (c : ℕ → 𝕜), (∀ m, d < m → c m = 0) → ∀ j,
      c j = ∑ m ∈ range (d + 1), c m * δ j m := by
    intro c hc j
    simp only [δ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · exact hc j (by omega)
  let γ : ℕ → 𝕜 := fun j ↦ ∑ m ∈ range (d + 1), (α m * a m n j + β m * b m n j)
  have hγ0 : ∀ j, 2 * d + 2 ≤ j → γ j = 0 := by
    intro j hj
    refine sum_eq_zero fun m hm ↦ ?_
    have hm' : m ≤ d := by simpa [Nat.lt_succ_iff] using hm
    rw [ha0 m hm' n j hj, hb0 m hm' n j hj, mul_zero, mul_zero, add_zero]
  have hSγ : ∀ j, S γ n j = ∑ m ∈ range (d + 1), (α m * S (a m n) n j + β m * S (b m n) n j) := by
    intro j
    simp only [S, γ, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  refine ⟨γ, hγ0, fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases lt_or_ge j (2 * d + 2) with hj | hj
    · refine le_trans ?_ (hN n hn j (mem_range.2 hj)).1.le
      rw [hexp α hα0 j, ← sum_sub_distrib]
      refine norm_sum_le_of_le _ fun m _ ↦ ?_
      rw [show α m * a m n j + β m * b m n j - α m * δ j m =
        α m * (a m n j - δ j m) + β m * b m n j by ring, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      · exact mul_le_mul_of_nonneg_right (hα m) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hβ m) (norm_nonneg _)
    · rw [hγ0 j hj, hα0 j (by omega), sub_zero, norm_zero]
      exact hη.le
  · change ‖S γ n j - β j‖ ≤ η
    rcases lt_or_ge j (2 * d + 2) with hj | hj
    · refine le_trans ?_ (hN n hn j (mem_range.2 hj)).2.le
      rw [hSγ, hexp β hβ0 j, ← sum_sub_distrib]
      refine norm_sum_le_of_le _ fun m _ ↦ ?_
      rw [show α m * S (a m n) n j + β m * S (b m n) n j - β m * δ j m =
        α m * S (a m n) n j + β m * (S (b m n) n j - δ j m) by ring, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
      · exact mul_le_mul_of_nonneg_right (hα m) (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hβ m) (norm_nonneg _)
    · have : S γ n j = 0 := sum_eq_zero fun i _ ↦ by rw [hγ0 (j + i) (by omega), mul_zero]
      rw [this, hβ0 j (by omega), sub_zero, norm_zero]
      exact hη.le

end MixingShiftPerturbations
