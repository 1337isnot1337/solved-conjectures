import Conjectures.MubayiConsecutive
import Conjectures.MubayiCrossing

/-! Bounds for the passage between consecutive numbers of parts. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

variable {D b : ℕ} {x δ : ℝ}

def entry (b D : ℕ) := coneBase D + (b:ℝ)*g*(24/(D:ℝ))^3

theorem entry_bounds (big : 40000*(b+1) ≤ D) :
    0 ≤ entry b D ∧ entry b D < 2/27 := by
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hb : 40000*((b:ℝ)+1) ≤ D := by exact_mod_cast big
  have h1 : (1:ℝ) ≤ D := by linarith
  have hs : (b:ℝ)*g*24^3 < 2/27*(D:ℝ)^2 := by
    unfold g
    nlinarith only [hb,show (0:ℝ) ≤ b from Nat.cast_nonneg b,mul_le_mul_of_nonneg_right h1 hd.le]
  unfold entry coneBase
  constructor
  · have hp : 0 ≤ 1 - 1/(D:ℝ) := sub_nonneg.mpr ((div_le_one hd).mpr h1)
    unfold g
    positivity
  field_simp
  linarith only [hs]

theorem past (hx : x < 2/27) (N : ℕ) : ∃ D ≥ N, x < coneBase D := by
  have z : 0 < 2/27 - x := by linarith
  obtain ⟨D,hD⟩ := exists_nat_gt (max (N:ℝ) ((2/27)/(2/27-x)))
  have h := (div_lt_iff₀ z).mp ((le_max_right _ _).trans_lt hD)
  have h' := (le_max_left _ _).trans_lt hD
  have dp : (0:ℝ) < D := (Nat.cast_nonneg N).trans_lt h'
  refine ⟨D,Nat.cast_le.mp h'.le,?_⟩
  unfold coneBase
  field_simp
  linarith

def Enough (δ : ℝ) (b : ℕ) := (24:ℝ)^3*16^3 ≤ (b:ℝ)*δ

theorem many (hd : 0 < δ) : ∃ b, Enough δ b := by
  obtain ⟨b,hb⟩ := exists_nat_gt ((24:ℝ)^3*16^3/δ)
  exact ⟨b,(div_le_iff₀ hd).mp hb.le⟩

theorem Enough.pays (h : Enough δ b) (hp : 0 < D) :
    (24/(D:ℝ))^3 ≤ (b:ℝ)*δ*(1/(16*(D:ℝ)))^3 := by
  unfold Enough at h
  rw [div_pow,div_pow,one_pow,mul_pow,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (by positivity)

def Gap (x ε : ℝ) := ∀ y, Realized y → x < y → x+ε < y

end
end LiuMubayiNonjump.Canopy
