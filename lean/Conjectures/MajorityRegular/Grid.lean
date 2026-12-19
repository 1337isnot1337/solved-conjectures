module

public import Conjectures.MajorityRegular.Certificate

/-!
# Integer bounds for the nine-site average at degree 83
-/

@[expose] public section

namespace RegularMajority.Smooth
noncomputable section
open Finset
open scoped Classical

/-- Floors, in units of 1/100000 of the largest edge weight. -/
def floorAt : ℕ → ℕ
  | 0 => 0
  | 1 => 52937
  | 2 => 9154
  | 3 => 0
  | 4 => 0
  | 5 => 3654
  | 6 => 1083
  | 7 => 603
  | 8 => 1804
  | _ => 1605

/-- Initial upper bounds on g(j+1)/H, followed by the ternary averages
of the nonnegative remainders, rounded up. -/
def grid : ℕ → ℕ → ℕ
  | 0, j => if j < 18 then 41000 else if j = 18 then 46401 else
      if j = 19 then 54517 else if j = 20 then 65243 else
      if j = 21 then 79773 else if j = 22 then 100000 else 0
  | i+1, j => (2 * (grid i j - floorAt i) + (grid i (j+1) - floorAt i) + 2) / 3

lemma grid_zero (i j : ℕ) (h : 23 ≤ j) : grid i j = 0 := by
  induction i generalizing j with
  | zero => simp [grid,show ¬j < 18 by omega,show j ≠ 18 by omega,
      show j ≠ 19 by omega,show j ≠ 20 by omega,show j ≠ 21 by omega,show j ≠ 22 by omega]
  | succ i ih => rw [grid,ih _ h,ih (j+1) (by omega)]; simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem grid_check : checkBelow (fun j => decide (grid 9 j ≤ floorAt 9)) 23 = true := by
  decide +kernel

def gridTest (n j : ℕ) : Bool :=
  decide (100000 * credit n (j+1) ≤ grid 0 j * credit n 23)

def inc (m : ℕ) : ℕ := if 75 ≤ m then 309 else 380

def top83 (m : ℕ) : ℕ :=
  10^7 * layer m 41 * (10000 * scale + (m-18) * credit (m-18) 23 * inc m) * 519^20

def bottom83 (m : ℕ) : ℕ :=
  9 * (3^m - ways m 42) * scale * 10000 * 500^20

def units83 (m : ℕ) : ℕ := if m < 41 then 0 else top83 m / bottom83 m + 1

def rowTest (m : ℕ) : Bool :=
  decide (units83 m ≤ 2118) && decide (m = 82 ∨ units83 m ≤ 1617) &&
    (decide (m < 41) || (checkBelow (checkStep (m-18)) 23 &&
      checkBelow (gridTest (m-18)) 23 &&
      decide (ways m 42 < 3^m) && decide (top83 m ≤ bottom83 m * units83 m)))

def sum83 : ℕ → ℕ
  | 0 => 0
  | m+1 => sum83 m + units83 m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem check83 :
    checkBelow rowTest 83 = true ∧ sum83 83 = 8349 ∧ units83 82 = 2118 := by
  decide +kernel

def X : ℝ := 8350 / 10^7
def Y : ℝ := 2118 / 10^7
def L : ℝ := 519 / 500
def K : ℝ := 529 / 500
def P : ℝ := 1 / (1-X)
def Q : ℝ := 1 + Y / (1-X)
def rho : ℝ := 791 / 1000
def goodInc : ℝ := 3041 / 100000
def fee : ℝ := 46 / 1000000
def slope (m : ℕ) : ℝ := (inc m : ℝ) / 10000
def weight (m : ℕ) : ℝ := (units83 m : ℝ) / 10^7

lemma Ynn : 0 ≤ Y := by norm_num [Y]
lemma Lge : 1 ≤ L := by norm_num [L]
lemma Qge : 1 ≤ Q := by norm_num [Q,X,Y]
lemma Pge : 1 ≤ P := by norm_num [P,X]
lemma rhonn : 0 ≤ rho := by norm_num [rho]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma prices : P^2 * Q^168 ≤ L ∧ P^3 * Q^252 ≤ K ∧
    rho * (Q^168-1) + (P^2-1) * Q^168 ≤ goodInc ∧
    (1-rho) * (Q-1) * Q^168 ≤ fee := by
  norm_num [P,Q,X,Y,L,K,rho,goodInc,fee]

def tariff : ℕ → ℝ
  | 0 => floorAt 9
  | k+1 => (floorAt (8-k) : ℝ) + K * tariff k

lemma tariff_nn (k : ℕ) : 0 ≤ tariff k := by
  have : 0 ≤ K := by norm_num [K]
  induction k with
  | zero => rw [tariff]; positivity
  | succ k ih => rw [tariff]; positivity

lemma tariff_bound : tariff 9 ≤ 100000 * rho := by
  norm_num [tariff,floorAt,K,rho]

lemma weight_sum (n : ℕ) : ∑ m ∈ range n, weight m = (sum83 n : ℝ) / 10^7 := by
  induction n with
  | zero => simp [sum83]
  | succ n ih => rw [sum_range_succ,ih,sum83,Nat.cast_add,add_div,weight]

lemma short {m : ℕ} (hm : m < 82) : weight m ≤ rho * Y := by
  have h := checked check83.1 (show m < 83 by omega)
  simp only [rowTest,Bool.and_eq_true,decide_eq_true_eq] at h
  have hu : (units83 m : ℝ) ≤ 1617 := by exact_mod_cast h.1.2.resolve_left (by omega)
  unfold weight rho Y
  linarith only [hu]

def Envelope (g : ℕ → ℝ) (H : ℝ) : Prop :=
  ∀ j, 100000 * g (j+1) ≤ (grid 0 j : ℝ) * H

lemma grid_bound {n : ℕ} (h : checkBelow (gridTest n) 23 = true) :
    Envelope (flow n) (peak n) := by
  intro j
  by_cases hj : j < 23
  · have e := checked h hj
    simp only [gridTest,decide_eq_true_eq] at e
    have he := Nat.cast_le (α := ℝ) |>.mpr e
    simp only [Nat.cast_mul,Nat.cast_ofNat] at he
    have hs : (0:ℝ) < scale := by exact_mod_cast Nat.factorial_pos 65
    simp only [flow,peak,ite_eq_left (show j+1 ≤ 23 by omega)]
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right he hs.le
  · simp [flow,grid_zero _ _ (by omega : 23 ≤ j),show ¬j+1 ≤ 23 by omega]

lemma row_bound {m : ℕ} (hm : 41 ≤ m) (hm' : m ≤ 82) :
    0 < levelCount m 41 ∧ Shift (m-18) 23 (flow (m-18)) (peak (m-18)) ∧
    Envelope (flow (m-18)) (peak (m-18)) ∧
    (layer m 41 : ℝ) * ((1 + ((m-18 : ℕ) : ℝ) * peak (m-18) * slope m) * L^20) ≤
      9 * levelCount m 41 * weight m := by
  have h := checked check83.1 (show m < 83 by omega)
  simp only [rowTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr hm, false_or] at h
  obtain ⟨_,⟨⟨hs,hg⟩,hpos⟩,hval⟩ := h
  refine ⟨sub_pos.mpr (by exact_mod_cast hpos),shift85 hs,grid_bound hg,?_⟩
  have hscale : (0:ℝ) < scale := by exact_mod_cast Nat.factorial_pos 65
  unfold top83 bottom83 at hval
  have lift := Nat.cast_le (α := ℝ) |>.mpr hval
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpos.le,Nat.cast_pow,Nat.cast_ofNat] at lift
  unfold L peak weight levelCount slope
  field_simp
  linarith only [lift]

theorem account : Account 41 84 weight X Y L := by
  refine ⟨by norm_num [X], Ynn, by norm_num [X], Lge, prices.1,
    by intro m; unfold weight; positivity, ?_, ?_⟩
  · rw [weight_sum,show 2*41+1 = 83 by decide,check83.2.1]
    norm_num [X]
  · intro m hm
    have h := checked check83.1 (show m < 83 by omega)
    simp only [rowTest,Bool.and_eq_true,decide_eq_true_eq] at h
    have hu : (units83 m : ℝ) ≤ 2118 := by exact_mod_cast h.1.1
    unfold weight Y
    linarith only [hu]

end
end RegularMajority.Smooth
