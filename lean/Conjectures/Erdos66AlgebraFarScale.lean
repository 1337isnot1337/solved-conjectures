module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraFarScale.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteGridTop
public import Conjectures.Erdos66ExperimentProb
public import Conjectures.Erdos66RemoteScale

/-!
Section 7. Convert a common large-scale threshold into simultaneous
bounds for every actual grid slot. The earlier stage and its endpoint
may vary below the selected later stage.
-/

@[expose] public section

namespace Erdos66.Remote

open Grid Real

variable {B : ℕ → ℕ} {A : Library} {c ε h : ℝ} {i j y x w : ℕ}

theorem slot_comparison (hs : (schedule B j).Slot x w) :
    w ≤ bits B j ∧ bits B j ≤ 6 * (schedule B j).d * w := by
  have v := valid B j
  obtain ⟨hw, hw'⟩ := hs.range v
  constructor
  · exact hw'.trans ((Nat.le_mul_of_pos_left _ (schedule B j).d_pos).trans (bits_bounds B j).1)
  · have hg := v.h_le.trans (Nat.mul_le_mul_left 2 hw)
    calc
      _ ≤ bits B (j + 1) := (strict_bits B).monotone (Nat.le_succ j)
      _ ≤ 3 * (schedule B j).d * (schedule B j).h := (bits_bounds B j).2
      _ ≤ 3 * (schedule B j).d * (2 * w) := Nat.mul_le_mul_left _ hg
      _ = _ := by ring

theorem slot_log (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) :
    h ^ 98 ≤ (w : ℝ) * log 2 ∧ (w : ℝ) * log 2 ≤ L B j := by
  have hd := H.d_le (d := (schedule B j).d) (ready ht le_rfl).slow
  have hh := zero_lt_one.trans_le H.h_one
  obtain ⟨hw, hb⟩ := slot_comparison hs
  have htwo := log_two_pos
  constructor
  · have hc : (bits B j : ℝ) ≤ 6 * ((schedule B j).d : ℝ) * (w : ℝ) := by exact_mod_cast hb
    have hl : h ^ 99 ≤ 6 * ((w : ℝ) * log 2) := by
      apply (mul_le_mul_iff_right₀ hh).mp
      calc
        _ = L B j := (pow_succ' h 99).symm.trans H.eq
        _ = (bits B j : ℝ) * log 2 := log_X B j
        _ ≤ 6 * h * w * log 2 := mul_le_mul_of_nonneg_right
          (hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
            (Nat.cast_nonneg _))) htwo.le
        _ = _ := by ring
    linarith only [gain H.large (by decide : 98 < 99), hl, pow_nonneg hh.le 98]
  · rw [L, log_X]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) htwo.le

theorem slot_size (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) : bits B j < w ^ 2 := by
  have hd := H.d_le (d := (schedule B j).d) (ready ht le_rfl).slow
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hh := (slot_log ht H hs).1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hu)
  have hg := gain H.large (by decide : 1 < 98)
  rw [pow_one] at hg
  have hdw : 6 * (schedule B j).d < w := by
    exact_mod_cast (show 6 * ((schedule B j).d : ℝ) < w by linarith only [hd, hg, hh, H.large])
  have hw := (valid B j).l_pos.trans_le (hs.range (valid B j)).1
  rw [sq]
  exact (slot_comparison hs).2.trans_lt (Nat.mul_lt_mul_of_pos_right hdw hw)

theorem slot_tiny (ht : Timing c B) (H : LargeScale (L B j) h 27 ε)
    (hs : (schedule B j).Slot x w) : exp (h ^ 80) ≤ (tiny w : ℝ) := by
  have hw : (w : ℝ) ≤ 2 * ((w / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show w ≤ 2 * (w / 2) + 1 by omega)
  have htiny : 0 < (tiny w : ℝ) := by unfold tiny; positivity
  rw [← Real.le_log_iff_exp_le htiny, tiny, log_power_two]
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [gain H.large (by decide : 80 < 98), (slot_log ht H hs).1,
    mul_le_mul_of_nonneg_right hw log_two_pos.le, hu, one_le_pow₀ H.h_one (n := 80)]

theorem slot_hash {W : Word} (H : LargeScale (L B j) h 27 ε)
    (h0 : 1 ≤ W.cost) (hc : W.cost ≤ log (L B j)) (hw : h ^ 98 ≤ log W.q) :
    exp (h ^ 96) ≤ (hashSize W.q : ℝ) := by
  have hh := zero_lt_one.trans_le H.h_one
  have hc0 := zero_lt_one.trans_le h0
  refine le_trans (exp_le_exp.mpr ?_) (hashSize_lower W.q)
  change h ^ 96 ≤ log W.q / W.cost ^ 2
  rw [le_div_iff₀ (pow_pos hc0 _)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hc0.le (hc.trans H.log_hi) 2) (pow_nonneg hh.le _)) ?_
  rw [← pow_add]
  exact hw

theorem slot_limits (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hs : (schedule B j).Slot x w) :
    Limits (A x w) ((L B j) ^ 5) (40 * (log (L B j)) ^ 2) (exp (h ^ 96)) := by
  let W := A x w
  have hw : h ^ 98 ≤ log W.q ∧ log W.q ≤ L B j := by
    unfold W
    rw [hA.radix, log_power_two]
    exact slot_log ht H hs
  have hc0 : 1 ≤ W.cost := (hA.stage_core hs).lo.trans (hA.stage_core hs).hi
  have hc : W.cost ≤ log (L B j) := limit_cost hA le_rfl hs
  have hl : 1 ≤ L B j := by rw [← H.eq]; exact one_le_pow₀ H.h_one
  have h2 : 2 * W.cost ≤ L B j := by
    have hg := gain H.large (by decide : 1 < 100)
    rw [pow_one, H.eq] at hg
    linarith only [hc,H.log_hi,H.large,hg]
  have hf : 20 * W.cost ^ 2 + 20 ≤ 40 * (log (L B j)) ^ 2 := by
    have hs' := pow_le_pow_left₀ (zero_le_one.trans hc0) hc 2
    linarith only [hs', one_le_pow₀ H.log_lo (n := 2)]
  refine ⟨h2.trans (le_self_pow₀ hl (by decide)), ?_, ?_, hf, slot_hash H hc0 hc hw.1⟩
  · change 2 * W.cost ≤ _
    nlinarith only [hc0,hf]
  · change 2 * (W.cost * log W.q ^ 3) ≤ _
    rw [← mul_assoc]
    have hlog := (pow_nonneg (zero_le_one.trans H.h_one) 98).trans hw.1
    calc
      _ ≤ L B j * (L B j) ^ 3 :=
        mul_le_mul h2 (pow_le_pow_left₀ hlog hw.2 3) (pow_nonneg hlog _) H.L_pos.le
      _ = (L B j) ^ 4 := (pow_succ' _ 3).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by decide)

theorem frame_scale (ht : Timing c B) (hA : Prepared B A)
    (H : LargeScale (L B j) h 27 ε) (hL : 80 ≤ log (L B j))
    (hij : i + 2 ≤ j) (hy : bits B i < y) (hy' : y ≤ bits B (i + 1)) :
    Frame B A i j y (√(log (L B j))) ((L B j) ^ 5) (40 * (log (L B j)) ^ 2)
      (exp (h ^ 96)) := by
  have hle : i ≤ j := by omega
  have hlow : (schedule B i).m ≤ y :=
    (Nat.le_add_right _ _).trans ((m_bounds B i).1.trans hy.le)
  have hl : 1 ≤ L B j := by rw [← H.eq]; exact one_le_pow₀ H.h_one
  have hp : 1 ≤ 40 * (log (L B j)) ^ 2 := by nlinarith only [hL]
  refine ⟨hA, hle, hlow, ?_, Real.one_le_sqrt.mpr H.log_lo, one_le_pow₀ hl, hp,
    Real.one_le_exp (pow_nonneg (zero_le_one.trans H.h_one) _), ?_,
    fun _ _ hs ↦ slot_limits ht hA H hs⟩
  · intro x w hx
    have hcost : (A x w).cost ≤ log (L B j) := limit_cost hA hle hx.1
    have hq := (hA.cost_limit (fun _ _ hs ↦ limit_cost hA hle hs) _ _ hx).1
    have hsq := ((A x w).tile.scale_sq).le.trans ((hA.stage_core hx.1).hi.trans hcost)
    exact ⟨hq, (Real.sqrt_sq (A x w).tile.scale_nonneg).symm.le.trans (Real.sqrt_le_sqrt hsq)⟩
  · intro x w hs
    have hb := slot_size ht H hs
    exact ⟨((strict_bits B).id_le _).trans_lt
      (((strict_bits B).monotone hle).trans_lt hb),
      hy'.trans_lt (((strict_bits B).monotone (by omega : i + 1 ≤ j)).trans_lt hb)⟩

end Erdos66.Remote
