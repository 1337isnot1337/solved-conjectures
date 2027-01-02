import Conjectures.RelayInitialSlope.Component

/-!
# The one-coordinate comparison

This file proves the inequalities (5) and (6) of the written proof. Inside a component the additive
constant from conditioning the references is the same on both sides, so the inequality is stated with
the unconditioned references.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
  {W : X → Y → ℝ} {V : X → Z → ℝ} {T : Y → Z → ℝ} {Ps : X → ℝ}

lemma sum_sq_le_sq {I : Type*} [Fintype I] (a : I → ℝ) : ∑ i, a i ^ 2 ≤ (∑ i, |a i|) ^ 2 := by
  have h : ∀ i, a i ^ 2 ≤ |a i| * ∑ i, |a i| := fun i => by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => abs_nonneg (a i)) (mem_univ i))
      (abs_nonneg _)
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  rw [← sum_mul, sq]

section
variable (hW : IsChannel W) (hV : IsChannel V) (hT : DegradedBy W V T)
  (hPs : CapacityAchieving W Ps) (ht : ¬ UnitSlopeTest W V Ps)
include hW hV hT hPs ht

/-- The mass of a component met by an input law supported on it. -/
lemma comp_mass_pos {z₀ : Z} {P : X → ℝ} (hP : IsLaw P)
    (hs : ∀ x, P x ≠ 0 → ∀ z ∉ comp V Ps z₀, V x z = 0) : 0 < ∑ z ∈ comp V Ps z₀, out Ps V z := by
  obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := P)
    (by rw [hP.sum_one]; exact one_ne_zero)
  obtain ⟨z, -, hz⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := V x)
    (by rw [(hV x).sum_one]; exact one_ne_zero)
  have hz' : z ∈ comp V Ps z₀ := by by_contra h; exact hz (hs x hx z h)
  exact sum_pos' (fun z _ => (out_isLaw hPs.1 hV).nonneg z) ⟨z, hz', outV_pos hW hV hT hPs hz⟩

/-- **Inequality (5).** With conditioned references `q'`, `b'` the quantities here are
`D(PV ‖ b')` and `D(PW ‖ q') - D(PV ‖ b') + P g`. The bound `G ≤ K (F - G + P g)` is
`G ≤ η (F + P g)` with `η = K / (1 + K) < 1`. -/
theorem exists_compare (z₀ : Z) : ∃ K : ℝ, 0 < K ∧ ∀ P, IsLaw P →
    (∀ x, P x ≠ 0 → ∀ z ∉ comp V Ps z₀, V x z = 0) →
    dv (out P V) (out Ps V) * Real.log 2 + Real.log (∑ z ∈ comp V Ps z₀, out Ps V z) ≤
      K * ((dv (out P W) (out Ps W) - dv (out P V) (out Ps V)) * Real.log 2 +
        (∑ x, P x * gapAt W Ps x) * Real.log 2) := by
  set S := comp V Ps z₀ with hS
  set β := ∑ z ∈ S, out Ps V z with hβ
  have hq := out_isLaw hPs.1 hW
  have hb := out_isLaw hPs.1 hV
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have g0 := gapAt_nonneg hW hPs
  let A : Option (Y × Z) → X → ℝ := fun i x => i.elim (gapAt W Ps x) fun v =>
    if out Ps W v.1 ≠ 0 ∧ T v.1 v.2 ≠ 0 then W x v.1 / out Ps W v.1 - V x v.2 / out Ps V v.2 else 0
  let B : Z → X → ℝ := fun z x => if z ∈ S then V x z - out Ps V z / β else 0
  have eA : ∀ (l : X → ℝ) v, ∑ x, A (some v) x * l x = if out Ps W v.1 ≠ 0 ∧ T v.1 v.2 ≠ 0 then
      out l W v.1 / out Ps W v.1 - out l V v.2 / out Ps V v.2 else 0 := fun l v => by
    simp only [A, Option.elim]
    split_ifs
    · unfold out; rw [sum_div, sum_div, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    · simp
  have eB : ∀ (l : X → ℝ) z, z ∈ S → ∑ x, B z x * l x =
      out l V z - (∑ x, l x) * (out Ps V z / β) := fun l z hz => by
    simp only [B, hz, ite_true]
    unfold out; rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  have eB' : ∀ (l : X → ℝ) z, z ∉ S → ∑ x, B z x * l x = 0 := fun l z hz => by simp [B, hz]
  obtain ⟨C, C0, hC⟩ := cone_bound A B (univ.filter fun x => ∀ z ∉ S, V x z = 0) (by
    intro l l0 ls hA z
    by_cases hz : z ∈ S
    swap
    · exact eB' l z hz
    rw [eB l z hz]
    have s0 : 0 ≤ ∑ x, l x := sum_nonneg fun x _ => l0 x
    rcases s0.eq_or_lt with h3 | h3
    · have h4 : ∀ x, l x = 0 := fun x =>
        (sum_eq_zero_iff_of_nonneg fun x _ => l0 x).1 h3.symm x (mem_univ x)
      simp [out, h4]
    set s := ∑ x, l x
    have hP : IsLaw fun x => l x / s :=
      ⟨fun x => div_nonneg (l0 x) h3.le, by rw [← sum_div]; exact div_self h3.ne'⟩
    have hsup : ∀ x, l x / s ≠ 0 → ∀ z ∉ S, V x z = 0 := fun x hx => by
      by_contra h
      have := ls x (by simpa using h)
      exact hx (by rw [this, zero_div])
    have h5 := out_eq_of_edges hW hV hT hPs ht hP hsup (fun x hx => by
      have h6 := hA none
      have h7 := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg (g0 x) (l0 x)).1 h6 x
        (mem_univ x)
      exact (mul_eq_zero.1 h7).resolve_right fun h => hx (by rw [h, zero_div]))
      (fun y z hy hz => by
        have h6 := hA (some (y, z))
        rw [eA, ite_eq_left ⟨hy.ne', hz.ne'⟩] at h6
        have h7 := sub_eq_zero.1 h6
        simp only at h7
        have e1 : out (fun x => l x / s) W y = out l W y / s := by
          unfold out; rw [sum_div]; exact sum_congr rfl fun x _ => by ring
        have e2 : out (fun x => l x / s) V z = out l V z / s := by
          unfold out; rw [sum_div]; exact sum_congr rfl fun x _ => by ring
        rw [e1, e2, div_right_comm, h7, div_right_comm]) z hz
    have e2 : out (fun x => l x / s) V z = out l V z / s := by
      unfold out; rw [sum_div]; exact sum_congr rfl fun x _ => by ring
    have b0 : 0 < β := comp_mass_pos hW hV hT hPs ht hP hsup
    rw [e2] at h5
    rw [← h5]; field_simp; ring)
  obtain ⟨M, M1, Mb, MW, MV⟩ := exists_ratio_bound hW hV hT hPs
  have M0 : 0 < M := by linarith
  set N := ∑ y, ∑ z, (out Ps W y * T y z)⁻¹ with hN
  have hinv : ∀ y z, 0 ≤ (out Ps W y * T y z)⁻¹ := fun y z =>
    inv_nonneg.2 (mul_nonneg (hq.nonneg y) ((hT.1 y).nonneg z))
  have N0 : 0 ≤ N := sum_nonneg fun y _ => sum_nonneg fun z _ => hinv y z
  have c0 : 0 ≤ mutInfo Ps W := MI_nonneg (ioLaw_isLaw hPs.1 hW) _ _
  set I : ℝ := (Fintype.card (Option (Y × Z)) : ℝ)
  have I0 : 0 ≤ I := Nat.cast_nonneg _
  refine ⟨M * C ^ 2 * I * (mutInfo Ps W / Real.log 2 + 8 * M * N) + 1, by positivity,
    fun P hP hsup => ?_⟩
  have b0 : 0 < β := comp_mass_pos hW hV hT hPs ht hP hsup
  have b1 : β ≤ 1 := by
    rw [← hb.sum_one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hb.nonneg z
  have hPV := out_isLaw hP hV
  have hPW := out_isLaw hP hW
  have hsupV : ∀ z ∉ S, out P V z = 0 := fun z hz => sum_eq_zero fun x _ => by
    by_cases hx : P x = 0
    · rw [hx, zero_mul]
    · rw [hsup x hx z hz, mul_zero]
  have hPb : ∀ z, out P V z ≠ 0 → out Ps V z ≠ 0 := fun z hz =>
    (outV_pos_of_out hW hV hT hPs ((hPV.nonneg z).lt_of_ne hz.symm)).ne'
  set γ := ∑ x, P x * gapAt W Ps x with hγ
  have γ0 : 0 ≤ γ := sum_nonneg fun x _ => mul_nonneg (hP.nonneg x) (g0 x)
  have γ1 : γ ≤ mutInfo Ps W := by
    have : γ ≤ ∑ x, P x * mutInfo Ps W := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (sub_le_self _ (dv_nonneg (hW x) hq fun y hy =>
        out_pos_of_row hW hPs hy.ne')) (hP.nonneg x)
    rwa [← sum_mul, hP.sum_one, one_mul] at this
  set D := (dv (out P W) (out Ps W) - dv (out P V) (out Ps V)) * Real.log 2 with hD
  have D0 : 0 ≤ D := mul_nonneg (sub_nonneg.2 (dv_out_le hW hV hT hPs hP)) l2.le
  have Deq := dv_sub_eq hW hV hT hPs hP
  rw [← hD] at Deq
  have sA : ∑ i, (∑ x, A i x * P x) ^ 2 ≤ mutInfo Ps W * γ + 8 * M * N * D := by
    rw [Fintype.sum_option]
    refine add_le_add ?_ ?_
    · have : ∑ x, A none x * P x = γ := sum_congr rfl fun x _ => mul_comm _ _
      rw [this, sq]; exact mul_le_mul_of_nonneg_right γ1 γ0
    · rw [Deq, Fintype.sum_prod_type, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [mul_sum]
      refine sum_le_sum fun z _ => ?_
      rw [eA]
      have e0 := edge_nonneg hW hV hT hPs hP y z
      split_ifs with h
      swap
      · rw [zero_pow two_ne_zero]; positivity
      have q0 := (hq.nonneg y).lt_of_ne h.1.symm
      have t0 := ((hT.1 y).nonneg z).lt_of_ne h.2.symm
      have br : (out P W y / out Ps W y - out P V z / out Ps V z) ^ 2 ≤
          8 * M * breg (out P W y / out Ps W y) (out P V z / out Ps V z) := by
        by_cases hy : out P W y = 0
        · have v0 := div_nonneg (hPV.nonneg z) (hb.nonneg z)
          have v1 := MV P hP z
          simp only [hy, zero_div, zero_sub, breg, zero_mul, neg_zero, zero_add, even_two,
            Even.neg_pow]
          nlinarith
        · have := breg_ge M0 (div_nonneg (hPW.nonneg y) (hq.nonneg y))
            (ratioV_pos hW hV hT hPs hP h.2 hy) (MW P hP y) (MV P hP z)
          rwa [div_le_iff₀ (by positivity), mul_comm] at this
      refine br.trans ?_
      have hle : (out Ps W y * T y z)⁻¹ ≤ N := by
        have h1 := single_le_sum (f := fun z => (out Ps W y * T y z)⁻¹) (fun z _ => hinv y z)
          (mem_univ z)
        have h2 := single_le_sum (f := fun y => ∑ z, (out Ps W y * T y z)⁻¹)
          (fun y _ => sum_nonneg fun z _ => hinv y z) (mem_univ y)
        exact h1.trans h2
      have hbr : breg (out P W y / out Ps W y) (out P V z / out Ps V z) ≤
          N * (out Ps W y * T y z * breg (out P W y / out Ps W y) (out P V z / out Ps V z)) := by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hle e0)
        field_simp
      calc _ ≤ 8 * M * (N * (out Ps W y * T y z *
            breg (out P W y / out Ps W y) (out P V z / out Ps V z))) :=
            mul_le_mul_of_nonneg_left hbr (by positivity)
        _ = _ := by ring
  have sA' : (∑ i, |∑ x, A i x * P x|) ^ 2 ≤ I * (mutInfo Ps W * γ + 8 * M * N * D) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |∑ x, A i x * P x|)
    simp only [sq_abs, card_univ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left sA I0)
  have sB := hC P hP.nonneg fun x hx => by
    by_contra h; exact hx (by simpa using hsup x h)
  have sG : dv (out P V) (out Ps V) * Real.log 2 + Real.log β ≤
      M * ∑ z, (∑ x, B z x * P x) ^ 2 := by
    rw [← sum_phi hβ b0 hPV hsupV hPb, mul_sum]
    refine (sum_le_sum fun z hz => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      fun z _ _ => mul_nonneg M0.le (sq_nonneg _))
    rw [eB P z hz, hP.sum_one, one_mul]
    by_cases h0 : out Ps V z = 0
    · rw [h0]; simp only [zero_div, zero_mul]; positivity
    have h1 := (hb.nonneg z).lt_of_ne (Ne.symm h0)
    calc out Ps V z / β * phi (out P V z * β / out Ps V z) ≤
        out Ps V z / β * (out P V z * β / out Ps V z - 1) ^ 2 :=
          mul_le_mul_of_nonneg_left (phi_le_sq (div_nonneg (mul_nonneg (hPV.nonneg z) b0.le) h1.le))
            (div_nonneg h1.le b0.le)
      _ = β * (out Ps V z)⁻¹ * (out P V z - out Ps V z / β) ^ 2 := by field_simp
      _ ≤ M * (out P V z - out Ps V z / β) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact (mul_le_of_le_one_left (inv_nonneg.2 h1.le) b1).trans (Mb z h0)
  have sB2 : ∑ z, (∑ x, B z x * P x) ^ 2 ≤ C ^ 2 * (I * (mutInfo Ps W * γ + 8 * M * N * D)) := by
    refine (sum_sq_le_sq _).trans ?_
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) sB 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left sA' (sq_nonneg _)
  have fin1 : mutInfo Ps W * γ + 8 * M * N * D ≤
      (mutInfo Ps W / Real.log 2 + 8 * M * N) * (D + γ * Real.log 2) := by
    have e : (mutInfo Ps W / Real.log 2 + 8 * M * N) * (D + γ * Real.log 2) =
        mutInfo Ps W * γ + 8 * M * N * D + mutInfo Ps W / Real.log 2 * D +
          8 * M * N * (γ * Real.log 2) := by field_simp; ring
    rw [e]
    have h1 : 0 ≤ mutInfo Ps W / Real.log 2 * D := by positivity
    have h2 : 0 ≤ 8 * M * N * (γ * Real.log 2) := by positivity
    linarith
  calc _ ≤ M * (C ^ 2 * (I * (mutInfo Ps W * γ + 8 * M * N * D))) :=
        sG.trans (mul_le_mul_of_nonneg_left sB2 M0.le)
    _ ≤ M * (C ^ 2 * (I * ((mutInfo Ps W / Real.log 2 + 8 * M * N) * (D + γ * Real.log 2)))) := by
        gcongr
    _ ≤ _ := by
        have : 0 ≤ D + γ * Real.log 2 := by positivity
        linear_combination this

/-- **Inequality (6).** One constant works for all components, all input laws `P` inside a component
and all relay output laws `r` which charge no zero of `PV`. -/
theorem exists_six : ∃ L : ℝ, 1 ≤ L ∧ ∀ z₀ P r, IsLaw P → IsLaw r →
    (∀ x, P x ≠ 0 → ∀ z ∉ comp V Ps z₀, V x z = 0) → (∀ z, r z ≠ 0 → out P V z ≠ 0) →
    dv r (out Ps V) ≤ dv (out P W) (out Ps W) + ∑ x, P x * gapAt W Ps x + L * dv r (out P V) := by
  have hb := out_isLaw hPs.1 hV
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M, M1, Mb, -, MV⟩ := exists_ratio_bound hW hV hT hPs
  choose K K0 hK using exists_compare hW hV hT hPs ht
  have k0 : ∀ z₀, 0 ≤ 2 * M ^ 2 * K z₀ := fun z₀ => by have := (K0 z₀).le; positivity
  refine ⟨2 + ∑ z₀, 2 * M ^ 2 * K z₀, ?_, fun z₀ P r hP hr hs hrp => ?_⟩
  · have := sum_nonneg fun z₀ (_ : z₀ ∈ univ) => k0 z₀
    linarith
  have b0 := comp_mass_pos hW hV hT hPs ht hP hs
  have b1 : ∑ z ∈ comp V Ps z₀, out Ps V z ≤ 1 := by
    rw [← hb.sum_one]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hb.nonneg z
  have hPV := out_isLaw hP hV
  have h1 := dv_triangle (r := r) (p := out P V) M1 (one_div_pos.2 (K0 z₀)) rfl b0 hb.nonneg hr hPV
    (fun z hz => sum_eq_zero fun x _ => by
      by_cases hx : P x = 0
      · rw [hx, zero_mul]
      · rw [hs x hx z hz, mul_zero])
    (fun z hz => (outV_pos_of_out hW hV hT hPs ((hPV.nonneg z).lt_of_ne hz.symm)).ne') hrp
    (fun z => by
      refine le_trans ?_ (MV P hP z)
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hPV.nonneg z) b1) (hb.nonneg z))
  have h2 := hK z₀ P hP hs
  set G := dv (out P V) (out Ps V) * Real.log 2 + Real.log (∑ z ∈ comp V Ps z₀, out Ps V z)
  have h3 : 1 / K z₀ * G ≤ (dv (out P W) (out Ps W) - dv (out P V) (out Ps V)) * Real.log 2 +
      (∑ x, P x * gapAt W Ps x) * Real.log 2 := by
    rw [one_div, inv_mul_le_iff₀ (K0 z₀)]; exact h2
  have h4 : 2 + 2 * M ^ 2 / (1 / K z₀) ≤ 2 + ∑ z₀, 2 * M ^ 2 * K z₀ := by
    have := single_le_sum (f := fun z₀ => 2 * M ^ 2 * K z₀) (fun z _ => k0 z) (mem_univ z₀)
    have e : 2 * M ^ 2 / (1 / K z₀) = 2 * M ^ 2 * K z₀ := by field_simp
    rw [e]; linarith
  have h5 : 0 ≤ dv r (out P V) := dv_nonneg hr hPV fun z hz =>
    (hPV.nonneg z).lt_of_ne (hrp z hz.ne').symm
  have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg h5 l2.le)
  rw [add_mul, one_mul] at h1
  refine le_of_mul_le_mul_right ?_ l2
  nlinarith

end

end RelayInitialSlope
