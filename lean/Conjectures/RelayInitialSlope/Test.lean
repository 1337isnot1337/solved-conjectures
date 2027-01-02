import Conjectures.RelayInitialSlope.Cone

/-!
# The unit-slope test and the one-coordinate comparison

The relay marginal is a degradation `V = W T` of the direct channel. The test asks for an active input
mixture whose two divergences from the capacity-achieving reference are equal and positive, with a
relay likelihood ratio which varies on the support of some row. When it fails, every row stays inside
one component of the relay alphabet, and inside each component the relay divergence is controlled by
the direct divergence and the gaps.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- The relay channel is the degradation of the direct channel by `T`. Only the marginals are related;
the observations themselves are conditionally independent. -/
def DegradedBy (W : X → Y → ℝ) (V : X → Z → ℝ) (T : Y → Z → ℝ) : Prop :=
  IsChannel T ∧ ∀ x z, V x z = ∑ y, W x y * T y z

/-- The relay channel is a stochastic degradation of the direct channel. -/
def Degraded (W : X → Y → ℝ) (V : X → Z → ℝ) : Prop := ∃ T, DegradedBy W V T

/-- **The unit-slope test** for the capacity-achieving input `Ps`. There is an input law `P` on rows
with zero gap such that `D(PW ‖ q) = D(PV ‖ b) > 0`, and the ratio `(PV)(z) / b(z)` takes two values on
the support of some row of `V`, active or not. -/
def UnitSlopeTest (W : X → Y → ℝ) (V : X → Z → ℝ) (Ps : X → ℝ) : Prop :=
  ∃ P, IsLaw P ∧ (∀ x, P x ≠ 0 → gapAt W Ps x = 0) ∧
    dv (out P W) (out Ps W) = dv (out P V) (out Ps V) ∧ 0 < dv (out P V) (out Ps V) ∧
    ∃ x z z', 0 < V x z ∧ 0 < V x z' ∧ out P V z / out Ps V z ≠ out P V z' / out Ps V z'

lemma dv_mul_log {S : Type*} [Fintype S] (p q : S → ℝ) :
    dv p q * Real.log 2 = ∑ s, p s * Real.log (p s / q s) := by
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold dv Real.logb
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by field_simp

variable {W : X → Y → ℝ} {V : X → Z → ℝ} {T : Y → Z → ℝ} {Ps P : X → ℝ}

lemma out_degraded (hT : DegradedBy W V T) (P : X → ℝ) (z : Z) :
    out P V z = ∑ y, out P W y * T y z := by
  unfold out
  simp only [hT.2, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma breg_ge {u w M : ℝ} (hM : 0 < M) (hu : 0 ≤ u) (hw : 0 < w) (huM : u ≤ M) (hwM : w ≤ M) :
    (u - w) ^ 2 / (8 * M) ≤ breg u w := by
  set s := (u - w) / (4 * M) with hs
  have s1 : s ≤ 1 / 4 := by rw [hs, div_le_iff₀ (by linarith)]; linarith
  have s2 : Real.exp s ≤ 2 := by
    refine (Real.exp_le_exp.2 (s1.trans (show (1 / 4 : ℝ) ≤ Real.log 2 by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); linarith))).trans_eq (Real.exp_log (by norm_num))
  have h1 := mul_le_breg (s := s) hu hw
  have h2 := exp_sub_le (by norm_num : (1 : ℝ) ≤ 2) s2
  have h3 : w * (Real.exp s - 1 - s) ≤ M * (s ^ 2 * 2) :=
    mul_le_mul hwM h2 (by have := Real.add_one_le_exp s; linarith) hM.le
  have e1 : (u - w) * s = (u - w) ^ 2 / (4 * M) := by rw [hs]; ring
  have e2 : M * (s ^ 2 * 2) = (u - w) ^ 2 / (8 * M) := by rw [hs]; field_simp; ring
  have e3 : (u - w) ^ 2 / (4 * M) = (u - w) ^ 2 / (8 * M) + (u - w) ^ 2 / (8 * M) := by
    field_simp; ring
  linarith

section
variable (hW : IsChannel W) (hV : IsChannel V) (hT : DegradedBy W V T)
  (hPs : CapacityAchieving W Ps)
include hW hV hT hPs

lemma outV_pos {x : X} {z : Z} (h : V x z ≠ 0) : 0 < out Ps V z := by
  rw [hT.2] at h
  obtain ⟨y, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [out_degraded hT]
  exact sum_pos' (fun y _ => mul_nonneg ((out_isLaw hPs.1 hW).nonneg y) ((hT.1 y).nonneg z))
    ⟨y, mem_univ _, mul_pos (out_pos_of_row hW hPs (left_ne_zero_of_mul h1))
      (((hT.1 y).nonneg z).lt_of_ne (right_ne_zero_of_mul h1).symm)⟩

lemma outV_pos_of_out {z : Z} (h : 0 < out P V z) : 0 < out Ps V z := by
  obtain ⟨x, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact outV_pos hW hV hT hPs (right_ne_zero_of_mul h1)

/-- The loss in divergence is a Bregman divergence averaged over the reference edges. -/
lemma dv_sub_eq (hP : IsLaw P) :
    (dv (out P W) (out Ps W) - dv (out P V) (out Ps V)) * Real.log 2 =
      ∑ y, ∑ z, out Ps W y * T y z *
        breg (out P W y / out Ps W y) (out P V z / out Ps V z) := by
  have hq := out_isLaw hPs.1 hW
  have hb := out_isLaw hPs.1 hV
  have hPW := out_isLaw hP hW
  have hPV := out_isLaw hP hV
  have key : ∀ y z, out Ps W y * T y z * breg (out P W y / out Ps W y) (out P V z / out Ps V z) =
      out P W y * T y z * Real.log (out P W y / out Ps W y) -
      out P W y * T y z * Real.log (out P V z / out Ps V z) - out P W y * T y z +
      out Ps W y * T y z * (out P V z / out Ps V z) := fun y z => by
    by_cases h0 : out Ps W y = 0
    · have : out P W y = 0 := by
        by_contra h
        exact (out_pos_of_out hW hPs ((hPW.nonneg y).lt_of_ne (Ne.symm h))).ne' h0
      simp [h0, this]
    by_cases h1 : T y z = 0
    · simp [h1]
    by_cases h2 : out P W y = 0
    · simp [h2, breg]
    have q0 := (hq.nonneg y).lt_of_ne (Ne.symm h0)
    have t0 := ((hT.1 y).nonneg z).lt_of_ne (Ne.symm h1)
    have p0 := (hPW.nonneg y).lt_of_ne (Ne.symm h2)
    have v0 : 0 < out P V z := by
      rw [out_degraded hT]
      exact sum_pos' (fun y _ => mul_nonneg (hPW.nonneg y) ((hT.1 y).nonneg z))
        ⟨y, mem_univ _, mul_pos p0 t0⟩
    have b0 := outV_pos_of_out hW hV hT hPs v0
    unfold breg
    rw [Real.log_div (div_pos p0 q0).ne' (div_pos v0 b0).ne']
    field_simp
  simp only [key, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ y, ∑ z, out P W y * T y z * Real.log (out P W y / out Ps W y) =
      dv (out P W) (out Ps W) * Real.log 2 := by
    rw [dv_mul_log]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul, ← mul_sum, (hT.1 y).sum_one, mul_one]
  have e2 : ∑ y, ∑ z, out P W y * T y z * Real.log (out P V z / out Ps V z) =
      dv (out P V) (out Ps V) * Real.log 2 := by
    rw [dv_mul_log, sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_mul, ← out_degraded hT]
  have e3 : ∑ y, ∑ z, out P W y * T y z = 1 := by
    simp only [← mul_sum, (hT.1 _).sum_one, mul_one]; exact hPW.sum_one
  have e4 : ∑ y, ∑ z, out Ps W y * T y z * (out P V z / out Ps V z) = 1 := by
    rw [sum_comm]
    simp only [← sum_mul, ← out_degraded hT]
    rw [← hPV.sum_one]
    refine sum_congr rfl fun z _ => ?_
    by_cases h : out Ps V z = 0
    · have : out P V z = 0 := by
        by_contra h'
        exact (outV_pos_of_out hW hV hT hPs ((hPV.nonneg z).lt_of_ne (Ne.symm h'))).ne' h
      simp [h, this]
    · field_simp
  rw [e1, e2, e3, e4]; ring

lemma ratioV_pos (hP : IsLaw P) {y : Y} {z : Z} (h : T y z ≠ 0) (h' : out P W y ≠ 0) :
    0 < out P V z / out Ps V z := by
  have v0 : 0 < out P V z := by
    rw [out_degraded hT]
    exact sum_pos' (fun y _ => mul_nonneg ((out_isLaw hP hW).nonneg y) ((hT.1 y).nonneg z))
      ⟨y, mem_univ _, mul_pos (((out_isLaw hP hW).nonneg y).lt_of_ne h'.symm)
        (((hT.1 y).nonneg z).lt_of_ne h.symm)⟩
  exact div_pos v0 (outV_pos_of_out hW hV hT hPs v0)

/-- A uniform bound for the two likelihood ratios. -/
lemma exists_ratio_bound : ∃ M : ℝ, 1 ≤ M ∧ (∀ z, out Ps V z ≠ 0 → (out Ps V z)⁻¹ ≤ M) ∧
    (∀ P, IsLaw P → ∀ y, out P W y / out Ps W y ≤ M) ∧
    ∀ P, IsLaw P → ∀ z, out P V z / out Ps V z ≤ M := by
  have hq := out_isLaw hPs.1 hW
  have hb := out_isLaw hPs.1 hV
  refine ⟨1 + ∑ y, (out Ps W y)⁻¹ + ∑ z, (out Ps V z)⁻¹, ?_, ?_, ?_, ?_⟩
  · have h1 : 0 ≤ ∑ y, (out Ps W y)⁻¹ := sum_nonneg fun y _ => inv_nonneg.2 (hq.nonneg y)
    have h2 : 0 ≤ ∑ z, (out Ps V z)⁻¹ := sum_nonneg fun y _ => inv_nonneg.2 (hb.nonneg y)
    linarith
  all_goals
    have h1 : 0 ≤ ∑ y, (out Ps W y)⁻¹ := sum_nonneg fun y _ => inv_nonneg.2 (hq.nonneg y)
    have h2 : 0 ≤ ∑ z, (out Ps V z)⁻¹ := sum_nonneg fun y _ => inv_nonneg.2 (hb.nonneg y)
  · intro z _
    have := single_le_sum (f := fun z => (out Ps V z)⁻¹) (fun y _ => inv_nonneg.2 (hb.nonneg y))
      (mem_univ z)
    linarith
  · intro P hP y
    have h3 := single_le_sum (f := fun y => (out Ps W y)⁻¹) (fun y _ => inv_nonneg.2 (hq.nonneg y))
      (mem_univ y)
    have h4 : out P W y ≤ 1 := by
      rw [← (out_isLaw hP hW).sum_one]
      exact single_le_sum (fun i _ => (out_isLaw hP hW).nonneg i) (mem_univ y)
    have h5 : out P W y / out Ps W y ≤ 1 * (out Ps W y)⁻¹ :=
      mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 (hq.nonneg y))
    linarith
  · intro P hP y
    have h3 := single_le_sum (f := fun y => (out Ps V y)⁻¹) (fun y _ => inv_nonneg.2 (hb.nonneg y))
      (mem_univ y)
    have h4 : out P V y ≤ 1 := by
      rw [← (out_isLaw hP hV).sum_one]
      exact single_le_sum (fun i _ => (out_isLaw hP hV).nonneg i) (mem_univ y)
    have h5 : out P V y / out Ps V y ≤ 1 * (out Ps V y)⁻¹ :=
      mul_le_mul_of_nonneg_right h4 (inv_nonneg.2 (hb.nonneg y))
    linarith

lemma edge_nonneg (hP : IsLaw P) (y : Y) (z : Z) :
    0 ≤ out Ps W y * T y z * breg (out P W y / out Ps W y) (out P V z / out Ps V z) := by
  have hq := out_isLaw hPs.1 hW
  have hPW := out_isLaw hP hW
  by_cases h1 : T y z = 0
  · simp [h1]
  by_cases h2 : out P W y = 0
  · refine mul_nonneg (mul_nonneg (hq.nonneg y) ((hT.1 y).nonneg z)) ?_
    have := div_nonneg ((out_isLaw hP hV).nonneg z) ((out_isLaw hPs.1 hV).nonneg z)
    simpa [h2, breg] using this
  · exact mul_nonneg (mul_nonneg (hq.nonneg y) ((hT.1 y).nonneg z)) (breg_nonneg
      (div_nonneg (hPW.nonneg y) (hq.nonneg y)) (ratioV_pos hW hV hT hPs hP h1 h2))

/-- Data processing. -/
lemma dv_out_le (hP : IsLaw P) : dv (out P V) (out Ps V) ≤ dv (out P W) (out Ps W) := by
  have h := dv_sub_eq hW hV hT hPs hP
  have h1 : 0 ≤ (dv (out P W) (out Ps W) - dv (out P V) (out Ps V)) * Real.log 2 := by
    rw [h]; exact sum_nonneg fun y _ => sum_nonneg fun z _ => edge_nonneg hW hV hT hPs hP y z
  have := nonneg_of_mul_nonneg_left h1 (Real.log_pos (by norm_num))
  linarith

/-- The two divergences agree exactly when the two likelihood ratios agree on every reference edge. -/
theorem dv_eq_iff_edges (hP : IsLaw P) : dv (out P W) (out Ps W) = dv (out P V) (out Ps V) ↔
    ∀ y z, 0 < out Ps W y → 0 < T y z → out P W y / out Ps W y = out P V z / out Ps V z := by
  have h := dv_sub_eq hW hV hT hPs hP
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  constructor
  · intro e y z hy hz
    rw [e, sub_self, zero_mul] at h
    have h1 := (sum_eq_zero_iff_of_nonneg fun y _ => sum_nonneg fun z _ =>
      edge_nonneg hW hV hT hPs hP y z).1 h.symm y (mem_univ y)
    have h2 := (sum_eq_zero_iff_of_nonneg fun z _ => edge_nonneg hW hV hT hPs hP y z).1 h1 z
      (mem_univ z)
    have h3 := (mul_eq_zero.1 h2).resolve_left (mul_pos hy hz).ne'
    by_cases h4 : out P W y = 0
    · simpa [h4, breg, eq_comm] using h3
    · obtain ⟨M, M1, -, M2, M3⟩ := exists_ratio_bound hW hV hT hPs
      have h5 := breg_ge (by linarith) (div_nonneg ((out_isLaw hP hW).nonneg y) hy.le)
        (ratioV_pos hW hV hT hPs hP hz.ne' h4) (M2 P hP y) (M3 P hP z)
      rw [h3, div_le_iff₀ (by linarith), zero_mul] at h5
      have := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
      linarith
  · intro e
    have h1 : ∑ y, ∑ z, out Ps W y * T y z *
        breg (out P W y / out Ps W y) (out P V z / out Ps V z) = 0 := by
      refine sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
      by_cases hy : out Ps W y = 0
      · simp [hy]
      by_cases hz : T y z = 0
      · simp [hz]
      have h2 := e y z (((out_isLaw hPs.1 hW).nonneg y).lt_of_ne (Ne.symm hy))
        (((hT.1 y).nonneg z).lt_of_ne (Ne.symm hz))
      have h3 : breg (out P W y / out Ps W y) (out P V z / out Ps V z) = 0 := by
        rw [h2]; unfold breg
        by_cases h0 : out P V z / out Ps V z = 0
        · simp [h0]
        · rw [div_self h0]; simp
      rw [h3, mul_zero]
    rw [h1] at h
    have := (mul_eq_zero.1 h).resolve_right l2
    linarith

/-- An active mixture whose ratios agree on the edges and vary on a row passes the test. -/
lemma test_of_edges (hP : IsLaw P) (ha : ∀ x, P x ≠ 0 → gapAt W Ps x = 0)
    (he : ∀ y z, 0 < out Ps W y → 0 < T y z → out P W y / out Ps W y = out P V z / out Ps V z)
    {x : X} {z z' : Z} (h1 : 0 < V x z) (h2 : 0 < V x z')
    (h : out P V z / out Ps V z ≠ out P V z' / out Ps V z') : UnitSlopeTest W V Ps := by
  refine ⟨P, hP, ha, (dv_eq_iff_edges hW hV hT hPs hP).2 he, ?_, x, z, z', h1, h2, h⟩
  have hp := fun z (hz : 0 < out P V z) => outV_pos_of_out hW hV hT hPs hz
  refine (dv_nonneg (out_isLaw hP hV) (out_isLaw hPs.1 hV) hp).lt_of_ne fun h0 => h ?_
  rw [eq_of_dv_eq_zero (out_isLaw hP hV) (out_isLaw hPs.1 hV) hp h0.symm,
    div_self (outV_pos hW hV hT hPs h1.ne').ne', div_self (outV_pos hW hV hT hPs h2.ne').ne']

/-- **The test is a family of linear programs.** Given `q` and the active rows, it asks for an active
mixture satisfying finitely many linear equalities, with a positive difference of two relay ratios
inside one row. -/
theorem unitSlopeTest_iff_edges : UnitSlopeTest W V Ps ↔
    ∃ P, IsLaw P ∧ (∀ x, P x ≠ 0 → gapAt W Ps x = 0) ∧
      (∀ y z, 0 < out Ps W y → 0 < T y z → out P W y / out Ps W y = out P V z / out Ps V z) ∧
      ∃ x z z', 0 < V x z ∧ 0 < V x z' ∧ 0 < out P V z / out Ps V z - out P V z' / out Ps V z' := by
  constructor
  · rintro ⟨P, hP, ha, h1, -, x, z, z', h3, h4, h5⟩
    refine ⟨P, hP, ha, (dv_eq_iff_edges hW hV hT hPs hP).1 h1, x, ?_⟩
    rcases lt_or_gt_of_ne h5 with h | h
    · exact ⟨z', z, h4, h3, sub_pos.2 h⟩
    · exact ⟨z, z', h3, h4, sub_pos.2 h⟩
  · rintro ⟨P, hP, ha, h1, x, z, z', h3, h4, h5⟩
    exact test_of_edges hW hV hT hPs hP ha h1 h3 h4 fun h => by rw [h, sub_self] at h5; linarith

end

end RelayInitialSlope
