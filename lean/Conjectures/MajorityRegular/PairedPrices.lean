module

public import Conjectures.MajorityRegular.ProfileSystem

/-!
# Induction hypotheses and the prices of long and short rows
-/

@[expose] public section

namespace RegularMajority.Paired
open Finset
open RegularMajority.ListBound (denom raw rawStep g H shift denom_pos)

open scoped Classical

/-- Hundreds of a unit in the comparison on each long row. -/
def cap (m : ℕ) : ℕ :=
  if m = 76 then 3038 else if m = 75 then 3240 else if m = 74 then 3380
  else if m = 73 then 3500 else if m = 72 then 3680 else 3980

def top (m : ℕ) := 10^7 * layer m 38 * (20*denom + (m-21) * raw (m-21) 17) * 21^22 * 105065
def bottom (m : ℕ) := 9 * (3^m - ways m 39) * denom * 20^23 * 100000

def units (m : ℕ) : ℕ :=
  if m < 38 then 0 else if m < 71 then top m / bottom m + 1 else
  if m = 76 then 3210 else if m = 75 then 2504 else if m = 74 then 1902 else
  if m = 73 then 1419 else if m = 72 then 1054 else 786

def total : ℕ → ℕ
 | 0 => 0
 | n+1 => total n + units n

def testRow (m : ℕ) : Bool :=
  decide (units m * 20^(76-m) ≤ 3210 * 17^(76-m)) &&
  decide (total (m+1) * 20^(76-m) ≤ 13100 * 17^(76-m)) &&
  decide (m = 76 ∨ units m * 43 * 20^(76-m) ≤ 3067 * 42 * 17^(76-m)) &&
  decide (ways m 39 < 3^m) &&
  (decide (m < 38) || if m < 71 then
    checkBelow (rawStep (m-21) 17) 17 && decide (top m ≤ bottom m * units m)
  else checkBelow (rawStep m 38) 38 &&
    decide (10^7 * layer m 38 * (2000+cap m) * 21 * 105065 ≤
      9 * (3^m - ways m 39) * units m * 2000 * 20 * 100000))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem check77 : checkBelow testRow 77 = true ∧ total 77 = 13003 := by decide +kernel

noncomputable section

def X : ℝ := 13100/10^7
def Y : ℝ := 3067/10^7
def W : ℝ := 3210/10^7
def P : ℝ := 1/(1-X)
def Q : ℝ := 1+W/(1-X)
def L : ℝ := 21/20
def L0 : ℝ := 105065 / 100000
def K : ℝ := 1075/1000
def K0 : ℝ := 1076/1000
def boost : ℝ := 43/42
def rho : ℝ := 17/20
def weight (m : ℕ) : ℝ := (units m : ℝ)/10^7
def limit (m : ℕ) : ℝ := (cap m : ℝ)/100

lemma Xpos : 0 ≤ X := by norm_num [X]
lemma Ypos : 0 ≤ Y := by norm_num [Y]
lemma Wpos : 0 ≤ W := by norm_num [W]
lemma Pge : 1 ≤ P := by norm_num [P,X]
lemma Qge : 1 ≤ Q := by norm_num [Q,W,X]
lemma Lge : 1 ≤ L := by norm_num [L]
lemma rhonn : 0 ≤ rho := by norm_num [rho]
lemma rho_one : rho ≤ 1 := by norm_num [rho]
lemma lnn (m : ℕ) : 0 ≤ limit m := by unfold limit; positivity
lemma wnn (m : ℕ) : 0 ≤ weight m := by unfold weight; positivity
lemma bnn : 0 ≤ boost := by norm_num [boost]
lemma bprice : boost * L = K := by norm_num [L,K,boost]

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
lemma single_price : P * Q^77 ≤ Counts.up 1 := by norm_num [P,Q,X,W,Counts.up,Counts.fee]
lemma two_price :
    2 * X * P + 77 * (2 * Y * P^2) ≤ L-1 ∧
    2 * X * P + 78 * (2 * Y * P^2) ≤ L0-1 ∧
    boost * W + Y * rho ≤ 2 * Y := by norm_num [boost,X,Y,P,L,L0,W,rho]
lemma pair_price :
    2 * layer 76 38 * (2297/1000) * (K*K0) ≤ 9 * (Counts.vol : ℝ) * (2*Y) := by
  have e : layer 76 38 = (76:ℕ).choose 38 * 2^38 := rfl
  have e' : (76:ℕ).choose 38 = 6892620648693261354600 := by decide +kernel
  rw [e,e']
  norm_num [K,K0,Y,Counts.vol]

lemma sum_weight (n : ℕ) : ∑ m ∈ range n, weight m = (total n : ℝ) / 10^7 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,ih,total,Nat.cast_add,add_div,weight]

lemma discounts {m : ℕ} (hm : m ≤ 76) :
    weight m ≤ W * rho^(76-m) ∧ (∑ j ∈ range (m+1), weight j) ≤ X * rho^(76-m) ∧
    (m ≠ 76 → boost * weight m ≤ Y * rho^(76-m)) := by
  have h := checked check77.1 (show m < 77 by omega)
  simp only [testRow,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,_⟩,_⟩ := h
  have e := Nat.cast_le (α := ℝ) |>.mpr h₁
  have e' := Nat.cast_le (α := ℝ) |>.mpr h₂
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e e'
  rw [sum_weight]
  unfold weight W X rho Y boost
  rw [div_pow]
  refine ⟨?_,?_,fun hn => ?_⟩
  · field_simp; linarith only [e]
  · field_simp; linarith only [e']
  · have e'' := Nat.cast_le (α := ℝ) |>.mpr (h₃.resolve_left hn)
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e''
    field_simp
    linarith only [e'']

/-- Only the individual removal prices use this account. -/
theorem account : Account 38 78 weight X W 2 := by
  refine ⟨Xpos,Wpos,by norm_num [X],by norm_num,by norm_num [X,W],wnn,?_,?_⟩
  · rw [sum_weight,show 2*38+1 = 77 by decide,check77.2]
    norm_num [X]
  · intro m hm
    exact (discounts hm).1.trans (mul_le_of_le_one_right Wpos (pow_le_one₀ rhonn rho_one))

theorem short_row {m : ℕ} (hm : 38 ≤ m) (hm' : m < 71) :
    0 < levelCount m 38 ∧ Shift (m-21) 17 (g (m-21) 17) (H (m-21) 17) ∧
    (layer m 38 : ℝ) * ((1 + ((m-21 : ℕ) : ℝ) * H (m-21) 17 * (L-1)) * (L^21 * (L * L0))) ≤
      9 * levelCount m 38 * weight m := by
  have h := checked check77.1 (show m < 77 by omega)
  simp only [testRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr hm,ite_eq_left hm',false_or] at h
  obtain ⟨⟨_,hpos⟩,hs,hval⟩ := h
  refine ⟨sub_pos.mpr (by exact_mod_cast hpos),shift hs,?_⟩
  have hs' := denom_pos
  unfold top bottom at hval
  have lift := Nat.cast_le (α := ℝ) |>.mpr hval
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpos.le,Nat.cast_pow,Nat.cast_ofNat] at lift
  unfold L L0 H weight levelCount
  field_simp
  linarith only [lift]

theorem long_row {m : ℕ} (hm : 71 ≤ m) (hm' : m ≤ 76) :
    0 < levelCount m 38 ∧ Shift m 38 (g m 38) (H m 38) ∧
    (layer m 38 : ℝ) * ((1 + limit m * (L-1)) * (L * L0)) ≤
      9 * levelCount m 38 * weight m := by
  have h := checked check77.1 (show m < 77 by omega)
  simp only [testRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr (show 38 ≤ m by omega),ite_eq_right (not_lt.mpr hm),false_or] at h
  obtain ⟨⟨_,hpos⟩,hs,hval⟩ := h
  refine ⟨sub_pos.mpr (by exact_mod_cast hpos),shift hs,?_⟩
  have lift := Nat.cast_le (α := ℝ) |>.mpr hval
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpos.le,Nat.cast_pow,Nat.cast_ofNat] at lift
  unfold L L0 weight levelCount limit
  field_simp
  linarith only [lift]

end
end RegularMajority.Paired
