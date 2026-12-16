module

public import Conjectures.MajorityRegular.Certificate

/-!
# Costs for less than 80 trials and the final-row budget
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset

def top (m : ℕ) : ℕ :=
  10^7 * layer m 40 * (25 * scale + (m-17) * credit (m-17) 23) * 26^19

def bottom (m : ℕ) : ℕ :=
  9 * (3^m - ways m 41) * scale * 25^20

def units (m : ℕ) : ℕ :=
  if m < 40 then 0 else if m = 80 then 2265 else top m / bottom m + 1

def total : ℕ → ℕ
  | 0 => 0
  | m+1 => total m + units m

def testRow (m : ℕ) : Bool :=
  decide (units m * 10^(80-m) ≤ 2265 * 9^(80-m)) &&
  decide (total (m+1) * 10^(80-m) ≤ 10160 * 9^(80-m)) &&
  (decide (m < 40 ∨ m = 80) || (checkBelow (checkStep (m-17)) 23 &&
    decide (ways m 41 < 3^m) && decide (top m ≤ bottom m * units m)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem check81 : checkBelow testRow 81 = true ∧ total 81 = 10133 ∧
    units 80 = 2265 ∧ ways 80 41 < 3^80 := by decide +kernel

noncomputable section
open scoped Classical

def X : ℝ := 10160 / 10^7
def Y : ℝ := 2265 / 10^7
def L : ℝ := 26 / 25
def P : ℝ := 1 / (1-X)
def rho : ℝ := 9 / 10
def weight (m : ℕ) : ℝ := (units m : ℝ) / 10^7
def factor : ℝ := 166 / 5

lemma Xpos : 0 ≤ X := by norm_num [X]
lemma Ypos : 0 ≤ Y := by norm_num [Y]
lemma Lge : 1 ≤ L := by norm_num [L]
lemma Ppos : 0 ≤ P := by norm_num [P,X]
lemma rhonn : 0 ≤ rho := by norm_num [rho]
lemma rho_one : rho ≤ 1 := by norm_num [rho]
lemma fpos : 0 ≤ factor := by norm_num [factor]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma prices : P^2 * (1 + Y/(1-X))^164 ≤ L := by
  norm_num [P,X,Y,L]

lemma sum_weight (n : ℕ) : ∑ m ∈ range n, weight m = (total n : ℝ) / 10^7 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,ih,total,Nat.cast_add,add_div,weight]

lemma discounts {m : ℕ} (hm : m ≤ 80) :
    weight m ≤ Y * rho^(80-m) ∧ (∑ j ∈ range (m+1), weight j) ≤ X * rho^(80-m) := by
  have h := checked check81.1 (show m < 81 by omega)
  simp only [testRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := Nat.cast_le (α := ℝ) |>.mpr h.1.1
  have e' := Nat.cast_le (α := ℝ) |>.mpr h.1.2
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e e'
  rw [sum_weight]
  unfold weight X Y rho
  rw [div_pow]
  constructor
  · field_simp
    linarith only [e]
  · field_simp
    linarith only [e']

theorem account : Account 40 82 weight X Y L := by
  refine ⟨Xpos,Ypos,by norm_num [X],Lge,prices,by intro m; unfold weight; positivity,?_,?_⟩
  · rw [sum_weight,show 2*40+1 = 81 by decide,check81.2.1]
    norm_num [X]
  · intro m hm
    exact (discounts hm).1.trans (mul_le_of_le_one_right Ypos (pow_le_one₀ rhonn rho_one))

lemma short_row {m : ℕ} (hm : 40 ≤ m) (hm' : m < 80) :
    0 < levelCount m 40 ∧ Shift (m-17) 23 (flow (m-17)) (peak (m-17)) ∧
    (layer m 40 : ℝ) * ((1 + ((m-17 : ℕ) : ℝ) * peak (m-17) * (L-1)) * L^19) ≤
      9 * levelCount m 40 * weight m := by
  have h := checked check81.1 (show m < 81 by omega)
  simp only [testRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr hm, ne_of_lt hm', false_or] at h
  obtain ⟨_,⟨⟨hs,hpos⟩,hval⟩⟩ := h
  refine ⟨sub_pos.mpr (by exact_mod_cast hpos),shift85 hs,?_⟩
  have hscale : (0:ℝ) < scale := by exact_mod_cast Nat.factorial_pos 65
  unfold top bottom at hval
  have lift := Nat.cast_le (α := ℝ) |>.mpr hval
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpos.le,Nat.cast_pow,Nat.cast_ofNat] at lift
  unfold L peak weight levelCount
  field_simp
  linarith only [lift]

def overhead : ℝ := factor * (2 * X + 164 * Y) * (L * P)

lemma last_row :
    0 < levelCount 80 40 ∧ (layer 80 40 : ℝ) * ((1 + overhead) * L^2) ≤
      9 * levelCount 80 40 * weight 80 := by
  have hc : layer 80 40 = 118205426072044662496343782189957120 := by decide +kernel
  have hw : ways 80 41 = 104393511845225411250224135107368001 := by decide +kernel
  rw [levelCount,weight,check81.2.2.1,hc,hw]
  norm_num [overhead,L,P,factor,X,Y]

end
end RegularMajority.ListBound
