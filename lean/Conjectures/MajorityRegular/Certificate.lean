module

public import Conjectures.MajorityRegular.System

/-!
# Integer certificate for s = 42, B = 86

Use d = 19 for every nonzero row. Thus r = 23 and 23 ≤ n = m-19 ≤ 65.
Represent the transfer coefficients over a common denominator 65!.
The checker verifies every division in the recurrence by multiplication.
-/

@[expose] public section

namespace RegularMajority
open Finset

def scale : ℕ := Nat.factorial 65

def credit (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (scale + j * (2 * credit n j)) / (n-j)

def checkStep (n j : ℕ) : Bool :=
  decide (credit n j ≤ credit n 23) &&
  decide (scale + j * (2 * credit n j) = (n-j) * credit n (j+1))

def checkBelow (test : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => checkBelow test i && test i

lemma checked {test : ℕ → Bool} {i n : ℕ}
    (h : checkBelow test n = true) (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkBelow,Bool.and_eq_true] at h
    by_cases e : i = n
    · subst n; exact h.2
    · exact ih h.1 (by omega)

/-- Cleared numerator and denominator of the required bound in units of 10⁻⁷. -/
def top85 (m : ℕ) : ℕ :=
  10^7 * layer m 42 * (250 * scale + (m-19) * credit (m-19) 23 * 9) * 259^21

def bottom85 (m : ℕ) : ℕ :=
  9 * (3^m - ways m 43) * scale * 250^22

def units85 (m : ℕ) : ℕ := if m < 42 then 0 else top85 m / bottom85 m + 1

def checkRow85 (m : ℕ) : Bool :=
  decide (units85 m ≤ 1889) &&
    (decide (m < 42) || (checkBelow (checkStep (m-19)) 23 &&
      decide (ways m 43 < 3^m) && decide (top85 m ≤ bottom85 m * units85 m)))

def sum85 : ℕ → ℕ
  | 0 => 0
  | m+1 => sum85 m + units85 m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem check85 : checkBelow checkRow85 85 = true ∧ sum85 85 = 7397 := by
  decide +kernel

noncomputable section
open scoped Classical

def flow (n j : ℕ) : ℝ := if j ≤ 23 then (credit n j : ℝ) / scale else 0
def peak (n : ℕ) : ℝ := (credit n 23 : ℝ) / scale

lemma shift85 {n : ℕ} (h : checkBelow (checkStep n) 23 = true) :
    Shift n 23 (flow n) (peak n) := by
  have hs : (0:ℝ) < scale := by exact_mod_cast Nat.factorial_pos 65
  have step (j : ℕ) (hj : j < 23) :
      credit n j ≤ credit n 23 ∧ scale + j * (2 * credit n j) = (n-j) * credit n (j+1) := by
    simpa only [checkStep,Bool.and_eq_true,decide_eq_true_eq] using checked h hj
  constructor
  · intro j
    unfold flow peak
    split
    next hj =>
      have le : credit n j ≤ credit n 23 := by
        rcases hj.eq_or_lt with h'|h'
        · rw [h']
        · exact (step j h').1
      exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast le) hs.le⟩
    next => exact ⟨le_rfl,by positivity⟩
  · intro j hj
    have e := Nat.cast_inj (R := ℝ) |>.mpr (step j hj).2
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e
    simp only [rate,flow,ite_eq_left (show j ≤ 23 by omega),ite_eq_left (show j+1 ≤ 23 by omega)]
    field_simp
    linarith only [e]
  · intro j hj
    simp [flow,not_le.mpr hj]

def L85 : ℝ := 259 / 250
def X85 : ℝ := 7500 / 10^7
def Y85 : ℝ := 1900 / 10^7
def weight85 (m : ℕ) : ℝ := (units85 m : ℝ) / 10^7

lemma weight_sum85 (n : ℕ) : ∑ m ∈ range n, weight85 m = (sum85 n : ℝ) / 10^7 := by
  induction n with
  | zero => simp [sum85]
  | succ n ih => rw [sum_range_succ,ih,sum85,Nat.cast_add,add_div,weight85]

lemma cost_power (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y) (n : ℕ) :
    (a - n*y) * (1+y/a)^n ≤ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) ih
    rw [Nat.cast_succ]
    field_simp
    nlinarith [show 0 ≤ (n:ℝ)*y^2 by positivity]

lemma price85 : (1/(1-X85))^2 * (1+Y85/(1-X85))^(2*86) ≤ L85 := by
  have hx : 0 < 1-X85 := by norm_num [X85]
  have hy : 0 ≤ Y85 := by norm_num [Y85]
  have h := cost_power _ _ hx hy 86
  rw [mul_comm 2 86, pow_mul, ← mul_pow]
  have he : 1/(1-X85)*(1+Y85/(1-X85))^86 ≤ 1/(1-X85-(86:ℕ)*Y85) := by
    rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hx (by norm_num [X85,Y85]),one_mul,mul_comm]
    exact h
  refine le_trans (pow_le_pow_left₀ (by positivity) he 2) ?_
  norm_num [X85,Y85,L85]

theorem budget85 : Budget 42 86 weight85 X85 Y85 L85 := by
  refine ⟨⟨by norm_num [X85], by norm_num [Y85], by norm_num [X85], by norm_num [L85],
    price85, by intro m; unfold weight85; positivity, ?_, ?_⟩, ?_⟩
  · rw [weight_sum85,show 2*42+1 = 85 by decide,check85.2]
    norm_num [X85]
  · intro m hm
    have h := checked check85.1 (show m < 85 by omega)
    simp only [checkRow85,Bool.and_eq_true,decide_eq_true_eq] at h
    have hu : (units85 m : ℝ) ≤ 1889 := by exact_mod_cast h.1
    unfold weight85 Y85
    linarith only [hu]
  intro m hm hm'
  have h := checked check85.1 (show m < 85 by omega)
  simp only [checkRow85,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr hm, false_or] at h
  obtain ⟨_,⟨hs,hpos⟩,hval⟩ := h
  refine ⟨sub_pos.mpr (by exact_mod_cast hpos),19,by decide,_,_,shift85 hs,?_⟩
  have hscale : (0:ℝ) < scale := by exact_mod_cast Nat.factorial_pos 65
  unfold top85 bottom85 at hval
  have lift := Nat.cast_le (α := ℝ) |>.mpr hval
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub hpos.le,Nat.cast_pow,Nat.cast_ofNat] at lift
  unfold L85 peak weight85 levelCount
  field_simp
  linarith only [lift]

end
end RegularMajority
