module

public import Conjectures.MajorityRegular.Certificate

/-!
# Exact prices for the 79–80 and 81–82 windows
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset

/-! ## Pivotal bounds

Use the same proof with a different list of integer weights for each window.
The denominator 80! works for every row of both windows.
-/

inductive Window
  | lower
  | upper

def Window.s : Window → ℕ
  | .lower => 39
  | .upper => 40

def Window.y : Window → ℕ
  | .lower => 2770
  | .upper => 2700

lemma Window.bounds (θ : Window) : 39 ≤ θ.s ∧ θ.s ≤ 40 := by
  cases θ <;> decide

def denom : ℕ := Nat.factorial 80

def raw (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (denom + j * (2 * raw n j)) / (n-j)

def rawStep (n r j : ℕ) : Bool :=
  decide (raw n j ≤ raw n r) && decide (denom + j * (2 * raw n j) = (n-j) * raw n (j+1))

/-- Transfer multiplier for the two longest rows in each window. -/
def cap (m : ℕ) : ℕ :=
  if m = 77 then 35 else if m = 78 then 31 else if m = 79 then 38 else 35

def top (θ : Window) (m : ℕ) : ℕ :=
  10^7 * layer m θ.s * (125 * denom + (m-19) * raw (m-19) (θ.s-19) * 6) * 131^21

def bottom (θ : Window) (m : ℕ) : ℕ :=
  9 * (3^m - ways m (θ.s+1)) * denom * 125^22

def units (θ : Window) (m : ℕ) : ℕ :=
  if m < θ.s then 0 else if m < 2*θ.s-1 then top θ m / bottom θ m + 1
  else if m = 77 then 2240 else if m = 79 then 2100 else θ.y

def total (θ : Window) : ℕ → ℕ
  | 0 => 0
  | m+1 => total θ m + units θ m

def testRow (θ : Window) (m : ℕ) : Bool :=
  decide (units θ m * 200^(2*θ.s-m) ≤ θ.y * 173^(2*θ.s-m)) &&
  decide (total θ (m+1) * 200^(2*θ.s-m) ≤ 12500 * 173^(2*θ.s-m)) &&
  decide (ways m (θ.s+1) < 3^m) &&
  (decide (m < θ.s) || if m < 2*θ.s-1 then
    checkBelow (rawStep (m-19) (θ.s-19)) (θ.s-19) &&
      decide (top θ m ≤ bottom θ m * units θ m)
  else checkBelow (rawStep m θ.s) θ.s &&
    decide (10^7 * layer m θ.s * (125 + cap m * 6) * 131^2 ≤
      9 * (3^m - ways m (θ.s+1)) * units θ m * 125^3))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
theorem checkRows (θ : Window) :
    checkBelow (testRow θ) (2*θ.s+1) = true ∧ total θ (2*θ.s+1) ≤ 12500 := by
  cases θ <;> decide +kernel

noncomputable section

def X : ℝ := 12500 / 10^7
def Y (θ : Window) : ℝ := θ.y / 10^7
def L : ℝ := 131 / 125
def P : ℝ := 1 / (1-X)
def Q (θ : Window) : ℝ := 1 + Y θ/(1-X)
def rho : ℝ := 173 / 200
def weight (θ : Window) (m : ℕ) : ℝ := (units θ m : ℝ) / 10^7

lemma Xpos : 0 ≤ X := by norm_num [X]
lemma Ypos (θ : Window) : 0 ≤ Y θ := by unfold Y; positivity
lemma Lge : 1 ≤ L := by norm_num [L]
lemma Pge : 1 ≤ P := by norm_num [P,X]
lemma Qge (θ : Window) : 1 ≤ Q θ := by cases θ <;> norm_num [Q,Y,X,Window.y]
lemma rhonn : 0 ≤ rho := by norm_num [rho]
lemma rho_one : rho ≤ 1 := by norm_num [rho]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma prices (θ : Window) : P^2 * (Q θ)^(2*(2*θ.s+2)) ≤ L := by
  cases θ <;> norm_num [P,Q,X,Y,L,Window.y,Window.s]

def g (n r j : ℕ) : ℝ := if j ≤ r then (raw n j : ℝ) / denom else 0
def H (n r : ℕ) : ℝ := (raw n r : ℝ) / denom

lemma denom_pos : (0:ℝ) < denom := by exact_mod_cast Nat.factorial_pos 80

theorem shift {n r : ℕ} (h : checkBelow (rawStep n r) r = true) : Shift n r (g n r) (H n r) := by
  have hs := denom_pos
  have step (j : ℕ) (hj : j < r) :
      raw n j ≤ raw n r ∧ denom + j * (2 * raw n j) = (n-j) * raw n (j+1) := by
    simpa only [rawStep,Bool.and_eq_true,decide_eq_true_eq] using checked h hj
  constructor
  · intro j
    unfold g H
    split
    next hj =>
      have le : raw n j ≤ raw n r := by
        rcases hj.eq_or_lt with h'|h'
        · rw [h']
        · exact (step j h').1
      exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast le) hs.le⟩
    next => exact ⟨le_rfl,by positivity⟩
  · intro j hj
    have e := Nat.cast_inj (R := ℝ) |>.mpr (step j hj).2
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e
    simp only [rate,g,ite_eq_left hj.le,ite_eq_left (show j+1 ≤ r by omega)]
    field_simp
    linarith only [e]
  · intro j hj
    simp [g,not_le.mpr hj]

variable {θ : Window}

lemma sum_weight (θ : Window) (n : ℕ) :
    ∑ m ∈ range n, weight θ m = (total θ n : ℝ) / 10^7 := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,ih,total,Nat.cast_add,add_div,weight]
lemma discounts {m : ℕ} (hm : m ≤ 2*θ.s) :
    weight θ m ≤ Y θ * rho^(2*θ.s-m) ∧ (∑ j ∈ range (m+1), weight θ j) ≤ X * rho^(2*θ.s-m) := by
  have h := checked (checkRows θ).1 (show m < 2*θ.s+1 by omega)
  simp only [testRow,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := Nat.cast_le (α := ℝ) |>.mpr h.1.1.1
  have e' := Nat.cast_le (α := ℝ) |>.mpr h.1.1.2
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e e'
  rw [sum_weight]
  unfold weight X Y rho
  rw [div_pow]
  constructor
  · field_simp
    linarith only [e]
  · field_simp
    linarith only [e']

theorem account (θ : Window) : Account θ.s (2*θ.s+2) (weight θ) X (Y θ) L := by
  refine ⟨Xpos,Ypos θ,by norm_num [X],Lge,prices θ,by intro m; unfold weight; positivity,?_,?_⟩
  · rw [sum_weight]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (checkRows θ).2) (by norm_num)
  · intro m hm
    exact (discounts hm).1.trans (mul_le_of_le_one_right (Ypos θ) (pow_le_one₀ rhonn rho_one))

theorem short_row {m : ℕ} (hm : θ.s ≤ m) (hm' : m < 2*θ.s-1) :
    0 < levelCount m θ.s ∧ Shift (m-19) (θ.s-19) (g (m-19) (θ.s-19)) (H (m-19) (θ.s-19)) ∧
    (layer m θ.s : ℝ) * ((1 + ((m-19 : ℕ) : ℝ) * H (m-19) (θ.s-19) * (L-1)) * L^21) ≤
      9 * levelCount m θ.s * weight θ m := by
  have h := checked (checkRows θ).1 (show m < 2*θ.s+1 by omega)
  simp only [testRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr hm,ite_eq_left hm',false_or] at h
  obtain ⟨⟨_,hpos⟩,hs,hval⟩ := h
  refine ⟨sub_pos.mpr (by exact_mod_cast hpos),shift hs,?_⟩
  have hs' := denom_pos
  unfold top bottom at hval
  have lift := Nat.cast_le (α := ℝ) |>.mpr hval
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpos.le,Nat.cast_pow,Nat.cast_ofNat] at lift
  unfold L H weight levelCount
  field_simp
  linarith only [lift]

theorem long_row {m : ℕ} (hm : 2*θ.s-1 ≤ m) (hm' : m ≤ 2*θ.s) :
    0 < levelCount m θ.s ∧ Shift m θ.s (g m θ.s) (H m θ.s) ∧
    (layer m θ.s : ℝ) * ((1 + cap m * (L-1)) * L^2) ≤
      9 * levelCount m θ.s * weight θ m := by
  have b := θ.bounds
  have h := checked (checkRows θ).1 (show m < 2*θ.s+1 by omega)
  simp only [testRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr (show θ.s ≤ m by omega),ite_eq_right (not_lt.mpr hm),false_or] at h
  obtain ⟨⟨_,hpos⟩,hs,hval⟩ := h
  refine ⟨sub_pos.mpr (by exact_mod_cast hpos),shift hs,?_⟩
  have lift := Nat.cast_le (α := ℝ) |>.mpr hval
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpos.le,Nat.cast_pow,Nat.cast_ofNat] at lift
  unfold L weight levelCount
  field_simp
  linarith only [lift]

end

end RegularMajority.ListBound
