module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraSampling.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteDyadic

/-!
Section 7. The released positions contribute their full square-root
scale to a word. In a dyadic band the unreduced top of a label
therefore gives a probability bound in terms of the free positions.
-/

@[expose] public section

namespace Erdos66.Remote

open Grid Experiment Real

variable {B : ℕ → ℕ} {A : Library} {i j y : ℕ} {v : V} {c : ℝ}

theorem released_scale (hA : Prepared B A) (i : ℕ) :
    √(K B i : ℝ) ≤ (word B A i).tile.scale := by
  let g := schedule B i
  have hg := valid B i
  have hfree (w : ℕ) : (Word.free w).tile.scale = √(↑(2 ^ w : ℕ) : ℝ) :=
    Digit.Tile.scale_free (q := 2 ^ w) (by positivity)
  have h : √(g.freeCount g.m 0 g.m : ℝ) ≤ (g.full A 0 g.m).tile.scale := by
    refine lower_induction hg (P := fun x w ↦
      √(g.freeCount g.m x w : ℝ) ≤ (g.full A x w).tile.scale) ?_ ?_ ?_
    · intro x _
      rw [full_zero, hfree]
      simp [freeCount]
    · intro x w hs
      rcases hs.cases with hr | ⟨hx, hw⟩
      · rw [hr.freeCount_eq le_rfl, hr.full A hg, Nat.cast_one, sqrt_one]
        exact (hA.stage_core hs).scale_lo
      · have hr : g.Released x w := Or.inr ⟨hx.ge, by rw [hx, hw]; exact le_rfl⟩
        have hle : x + w ≤ g.m := hs.end_le
        rw [hr.freeCount_eq le_rfl, hr.full A hg, min_eq_left (by omega), hfree]
    · intro x w n h₁ h₂
      rw [freeCount_add, full_add, Nat.cast_mul, sqrt_mul (Nat.cast_nonneg _)]
      change _ ≤ ((g.full A x w).tile.join (g.full A (x + w) n).tile).scale
      rw [Digit.Tile.scale_join]
      exact mul_le_mul h₁ h₂ (sqrt_nonneg _) (Digit.Tile.scale_nonneg _)
  have h0 : g.freeBits 0 = 0 := by simp [freeBits]
  rw [freeCount, zero_add, min_self, _root_.min_zero, h0, Nat.sub_zero, freeBits_m] at h
  exact h

theorem band_free (hs : Spans B i y) :
    freeStrings (schedule B i) y =
      2 * (↑(2 ^ (y - 1 - (schedule B i).m) : ℕ) : ℝ) * K B i := by
  have hm := hs.lower
  rw [freeStrings, freeBits_top _ hm.le, K, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    pow_add, show y - (schedule B i).m = y - 1 - (schedule B i).m + 1 by omega, pow_succ]
  ring

theorem label_sample (hc : 0 < c) (ht : Timing c B) (hA : Prepared B A)
    (hij : i ≤ j) (hs : Spans B i y) (hv : v ∈ labels B A (i,y)) :
    p c B A v ∈ Set.Icc 0 (√(128 * c * L B j) / √(freeStrings (schedule B i) y)) := by
  obtain ⟨he, hd⟩ := label_dyad hA hs hv
  let κ : ℕ := 2 ^ (y - 1 - (schedule B i).m)
  have hk : 0 < κ := by unfold κ; positivity
  have hq : κ ≤ v.2 / (word B A i).q := by
    exact le_of_not_gt fun h ↦ (Finset.mem_Ico.mp hd).1.not_gt
      ((power_div (radix hA i) (Nat.le_sub_one_of_lt hs.lower) _).mp h)
  have hL : L B i ≤ L B j := log_le_log (Nat.cast_pos.mpr (X_pos B i))
    (Nat.cast_le.mpr ((strict_X B).monotone hij))
  have hE := (energy hc B i).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 64)) hc.le)
  have hu := scale_lo ht hA i
  have hs' := Digit.sample_le hc hu hk hq (Nat.mod_lt v.2 (word B A i).pos) (dvd_refl _)
    ((Nat.mod_add_div _ _).trans_le (hs.stage hd).2.le) hE
  rw [Nat.mod_add_div] at hs'
  rw [p, he]
  refine ⟨Digit.sample_nonneg _ _ (Digit.Tile.density_pos hu).le _, hs'.trans ?_⟩
  have hK : (0 : ℝ) < K B i := Nat.cast_pos.mpr (K_pos B i)
  have hκ : (0 : ℝ) < κ := Nat.cast_pos.mpr hk
  refine (div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr hK)
    (released_scale hA i)).trans_eq ?_
  rw [← sqrt_div' _ hK.le, ← sqrt_div' _ (freeStrings_pos _ _).le, band_free hs]
  change √(c * (64 * L B j) / (κ : ℝ) / (K B i : ℝ)) =
    √(128 * c * L B j / (2 * (κ : ℝ) * K B i))
  congr 1
  field_simp
  ring

end Erdos66.Remote
