module

public import Conjectures.ErdosBarrierHeights.JointLimit

/-!
# From the window to the uniform law on `[2, X]` and to natural density
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Set MeasureTheory ProbabilityTheory PomeranceSarkozy
open scoped Topology NNReal ENNReal

/-- The uniform probability on the integers in `[2, X]` (a point mass at `2` if `X < 2`). -/
noncomputable def uniformFromTwo (X : ℕ) : ProbabilityMeasure ℕ :=
  sourceFinsetSample (Finset.Icc 2 (max X 2)) (Finset.nonempty_Icc.2 (le_max_right _ _))

open Classical in
theorem uniformFromTwo_real {X : ℕ} (hX : 2 ≤ X) (A : Set ℕ) :
    (uniformFromTwo X : Measure ℕ).real A =
      (((Finset.Icc 2 X).filter fun n => n ∈ A).card : ℝ) / (X - 1) := by
  rw [uniformFromTwo, sourceFinsetSample_real, max_eq_left hX, Nat.card_Icc]
  congr 1
  rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem finsetSample_sub_le {S T : Finset ℕ} (hT : T.Nonempty) (hTS : T ⊆ S) (A : Set ℕ) :
    |(sourceFinsetSample S (hT.mono hTS) : Measure ℕ).real A -
      (sourceFinsetSample T hT : Measure ℕ).real A| ≤ ((S.card : ℝ) - T.card) / S.card := by
  classical
  rw [sourceFinsetSample_real, sourceFinsetSample_real]
  have ht : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hts : (T.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
  have hs : (0 : ℝ) < S.card := ht.trans_le hts
  set x : ℝ := ((S.filter fun n => n ∈ A).card : ℝ)
  set y : ℝ := ((T.filter fun n => n ∈ A).card : ℝ)
  have h1 : y ≤ x := by
    simp only [x, y]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hTS)
  have h2 : y ≤ T.card := by simp only [y]; exact_mod_cast Finset.card_filter_le _ _
  have h3 : x + T.card ≤ y + S.card := by
    have h4 : (S.filter fun n => n ∈ A) ⊆ (T.filter fun n => n ∈ A) ∪ (S \ T) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hn ⊢
      tauto
    have h5 := (Finset.card_le_card h4).trans (Finset.card_union_le _ _)
    have h6 := Finset.card_sdiff_add_card_eq_card hTS
    have h7 : (S.filter fun n => n ∈ A).card + T.card ≤
        (T.filter fun n => n ∈ A).card + S.card := by omega
    simp only [x, y]
    exact_mod_cast h7
  have hy0 : 0 ≤ y := Nat.cast_nonneg _
  have h8 : y / S.card ≤ y / T.card := by gcongr
  have h9 : y / T.card - y / S.card ≤ ((S.card : ℝ) - T.card) / S.card := by
    rw [div_sub_div _ _ ht.ne' hs.ne', div_le_div_iff₀ (by positivity) hs]
    have : y * (S.card - T.card) ≤ T.card * ((S.card : ℝ) - T.card) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right this hs.le]
  have h10 : x / S.card ≤ y / S.card + ((S.card : ℝ) - T.card) / S.card := by
    rw [← add_div]; gcongr; linarith
  have h11 : y / S.card ≤ x / S.card := by gcongr
  rw [abs_le]
  constructor <;> linarith

theorem psStart_div_tendsto : Tendsto (fun X : ℕ => (psStart X : ℝ) / X) atTop (𝓝 0) := by
  have h1 : Tendsto (fun X : ℕ => (√(X : ℝ))⁻¹ + (X : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).add
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ h1
  filter_upwards [eventually_gt_atTop 0] with X hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have h2 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg (X : ℝ))).le
  have h3 : √(X : ℝ) / X = (√(X : ℝ))⁻¹ := Real.sqrt_div_self
  calc (psStart X : ℝ) / X ≤ (√(X : ℝ) + 1) / X := by unfold psStart; gcongr
    _ = _ := by rw [add_div, h3, one_div]

/-- The uniform law on `[2, X]` and the window law have the same event probabilities in the
limit. -/
theorem uniform_sub_window_tendsto (A : ℕ → Set ℕ) :
    Tendsto (fun X => (uniformFromTwo X : Measure ℕ).real (A X) -
      (sourceWindowSample X : Measure ℕ).real (A X)) atTop (𝓝 0) := by
  have h1 := psStart_div_tendsto.const_mul 2
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [psWindowStart_gt, eventually_ge_atTop 2] with X hX hX2
  have hT : (Finset.Icc (psStart X) X).Nonempty := Finset.nonempty_Icc.2 (ceil_sqrt_le_nat X)
  have hTS : Finset.Icc (psStart X) X ⊆ Finset.Icc 2 (max X 2) := by
    rw [max_eq_left hX2]; exact Finset.Icc_subset_Icc_left (by omega)
  have h2 := finsetSample_sub_le hT hTS (A X)
  refine h2.trans ?_
  have hc : psStart X ≤ X := ceil_sqrt_le_nat X
  have hX2' : (2 : ℝ) ≤ X := by exact_mod_cast hX2
  rw [max_eq_left hX2, Nat.card_Icc, Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
  have h3 : (0 : ℝ) ≤ psStart X := Nat.cast_nonneg _
  nlinarith

theorem window_real_inter (X : ℕ) (A : Set ℕ) :
    (sourceWindowSample X : Measure ℕ).real (A ∩ Finset.Icc (psStart X) X) =
      (sourceWindowSample X : Measure ℕ).real A := by
  classical
  rw [sourceWindowSample_real, sourceWindowSample_real]
  congr 2
  refine congrArg Finset.card (Finset.ext fun n => ?_)
  simp only [Finset.mem_filter, mem_inter_iff, Finset.mem_coe, psStart]
  tauto

theorem uniform_event_tendsto {A : ℕ → Set ℕ} {c : ℝ}
    (h : Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real (A X)) atTop (𝓝 c)) :
    Tendsto (fun X => (uniformFromTwo X : Measure ℕ).real (A X)) atTop (𝓝 c) := by
  have h1 := (uniform_sub_window_tendsto A).add h
  rw [zero_add] at h1
  exact h1.congr fun X => by ring

theorem densityOne_of_window {P : ℕ → Prop}
    (h : Tendsto (fun X => (sourceWindowSample X : Measure ℕ).real {n | ¬ P n}) atTop (𝓝 0)) :
    DensityOne P := by
  classical
  have h1 := (uniform_event_tendsto h).add (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at h1
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ h1
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  rw [uniformFromTwo_real hX, Function.comp, ← one_div]
  have h2 : (Finset.Icc 1 X).filter (fun n => ¬ P n) ⊆
      (Finset.Icc 2 X).filter (fun n => n ∈ {n | ¬ P n}) ∪ {1} := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, mem_ofPred_eq,
      Finset.mem_singleton] at hn ⊢
    by_cases h1 : n = 1
    · exact Or.inr h1
    · exact Or.inl ⟨⟨by omega, hn.1.2⟩, hn.2⟩
  have h3 : (((Finset.Icc 1 X).filter fun n => ¬ P n).card : ℝ) ≤
      (((Finset.Icc 2 X).filter fun n => n ∈ {n | ¬ P n}).card : ℝ) + 1 := by
    have := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at this
    exact_mod_cast this
  have h4 : (((Finset.Icc 2 X).filter fun n => n ∈ {n | ¬ P n}).card : ℝ) / X ≤
      (((Finset.Icc 2 X).filter fun n => n ∈ {n | ¬ P n}).card : ℝ) / (X - 1) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) (by linarith)
  have h5 := div_le_div_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) X)
  rw [add_div] at h5
  convert h5.trans (add_le_add h4 le_rfl)

/-- On the window the iterated logarithm is within one of its value at `X`. -/
theorem loglog_window : ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, psStart X ≤ n → n ≤ X →
    psL X - 1 ≤ Real.log (Real.log n) ∧ Real.log (Real.log n) ≤ psL X := by
  filter_upwards [eventually_ge_atTop 3] with X hX n h1 h2
  have hX0 : (1 : ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hlX : 0 < Real.log X := Real.log_pos hX0
  have h3 : √(X : ℝ) ≤ n := Nat.ceil_le.1 h1
  have h4 : Real.log X / 2 ≤ Real.log n := by
    rw [← Real.log_sqrt (by positivity)]
    exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) h3
  have hn0 : (0 : ℝ) < n := (Real.sqrt_pos.2 (by linarith)).trans_le h3
  constructor
  · have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_div hlX.ne' (by norm_num)] at h5
    have := Real.log_two_lt_d9
    unfold psL
    linarith
  · exact Real.log_le_log (by linarith) (Real.log_le_log hn0 (by exact_mod_cast h2))

end ErdosBarrierHeights
