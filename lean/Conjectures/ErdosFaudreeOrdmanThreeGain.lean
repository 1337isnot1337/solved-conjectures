import Conjectures.ErdosFaudreeOrdmanListMeans
import Conjectures.ErdosFaudreeOrdmanArms

/-! On a clique a single distinguished type can earn a larger
high-score adjustment. The two mean list lengths may be chosen
with one of them integral, whatever the ratio of masses. -/

namespace ErdosFaudreeOrdmanRectangle.Three
open Finset Matching
noncomputable section

theorem gain_base (x : ℝ) : x - 1/4 ≤ gain x := by
  unfold gain
  nlinarith [sq_nonneg (x-(⌊x⌋₊:ℝ)-1/2)]

theorem gain_middle {b : ℝ} (lo : 1 ≤ b) (hi : b ≤ 2) :
    gain b = b^2 - 2*b + 2 := by
  rcases hi.eq_or_lt with he|he
  · subst b; norm_num [gain]
  have eq : ⌊b⌋₊ = 1 := Nat.floor_eq_iff (by linarith) |>.mpr (by norm_num; exact ⟨lo,he⟩)
  rw [gain,eq]
  push_cast
  ring

variable {h d p a b : ℝ}

theorem mid (hp : Two.Arm h d p) (low : 1/2 ≤ p) (lo : 1 ≤ b) (hi : b ≤ 2) :
    2 + (24/31) * (2*p-1) * 3 * b ≤ gain 3 * h + gain b * d := by
  have s := hp 2 2
  have t := hp 3 2
  have z := hp 1 1
  norm_num at s t z
  have g : gain b ≤ 2 := by rw [gain_middle lo hi]; nlinarith
  have f : 1 ≤ gain b := by rw [gain_middle lo hi]; nlinarith [sq_nonneg (b-1)]
  have poly : 24/31*3*b ≤ 1+2*gain b := by
    rw [gain_middle lo hi]
    nlinarith [sq_nonneg (31*b-49)]
  have three : gain 3 = 3 := by norm_num [gain]
  rw [three]
  linarith only [mul_nonneg (sub_nonneg.mpr f) (show 0 ≤ 1-p by linarith),
    mul_le_mul_of_nonneg_left s (sub_nonneg.mpr f),
    mul_le_mul_of_nonneg_left t (show 0 ≤ 3-gain b by linarith),
    mul_le_mul_of_nonneg_right poly (show 0 ≤ 2*p-1 by linarith)]

theorem short (hp : Two.Arm h d p) (low : 1/2 ≤ p) (lo : 2 ≤ a) (hi : a ≤ 3) :
    2 + (24/31) * (2*p-1) * a * 2 ≤ gain a * h + gain 2 * d := by
  have s := hp 2 2
  have t := hp 2 1
  norm_num at s t
  have high : 2 ≤ gain a := by
    have ha : 2 ≤ ⌊a⌋₊ := Nat.le_floor (by norm_num; exact lo)
    have ha' : 2 ≤ (⌊a⌋₊:ℝ) := by exact_mod_cast ha
    unfold gain
    nlinarith [sq_nonneg (a-(⌊a⌋₊:ℝ))]
  have poly : 24/31*a*2 ≤ gain a+2 := by
    linarith [gain_base a]
  have two : gain 2 = 2 := by norm_num [gain]
  rw [two]
  linarith only [s,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_right poly (show 0 ≤ 2*p-1 by linarith)]

theorem long (hp : Two.Arm h d p) (low : 1/2 ≤ p) (lo : 3 ≤ a) :
    2 + (24/31) * (2*p-1) * a * 1 ≤ gain a * h + gain 1 * d := by
  have s := hp 3 2
  have t := hp 2 1
  norm_num at s t
  have high : 3 ≤ gain a := by
    have ha : 3 ≤ ⌊a⌋₊ := Nat.le_floor (by norm_num; exact lo)
    have ha' : 3 ≤ (⌊a⌋₊:ℝ) := by exact_mod_cast ha
    unfold gain
    nlinarith [sq_nonneg (a-(⌊a⌋₊:ℝ))]
  have poly : 24/31*a ≤ gain a := by linarith [gain_base a]
  have one : gain 1 = 1 := by norm_num [gain]
  rw [one]
  linarith only [s,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr high),
    mul_le_mul_of_nonneg_right poly (show 0 ≤ 2*p-1 by linarith)]

def Earn (h d p x y : ℝ) := ∃ r : ℝ, 0 < r ∧
  2 + (24/31) * (2*p-1) * (r*x) * (r*y) ≤ gain (r*x)*h + gain (r*y)*d

theorem ordered {x y : ℝ} (hp : Two.Arm h d p) (low : 1/2 ≤ p)
    (hy : 0 < y) (le : y ≤ x) : Earn h d p x y := by
  have hx := hy.trans_le le
  by_cases small : 2*x ≤ 3*y
  · refine ⟨2/y, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne']
    apply short hp low <;> field_simp <;> linarith
  by_cases big : 3*y ≤ x
  · refine ⟨1/y, by positivity, ?_⟩
    rw [div_mul_cancel₀ _ hy.ne']
    apply long hp low
    field_simp
    linarith
  refine ⟨3/x, by positivity, ?_⟩
  rw [div_mul_cancel₀ _ hx.ne']
  apply mid hp low <;> field_simp <;> linarith

theorem earn {x y : ℝ} (hp : Two.Arm h d p) (low : 1/2 ≤ p)
    (hx : 0 < x) (hy : 0 < y) : Earn h d p x y := by
  rcases le_total y x with le|le
  · exact ordered hp low hy le
  have opp : Two.Arm d h p := by
    intro a b
    linarith only [hp b a]
  obtain ⟨r,hr,h⟩ := ordered opp low hx le
  exact ⟨r,hr,by linarith only [h]⟩

end
end ErdosFaudreeOrdmanRectangle.Three
