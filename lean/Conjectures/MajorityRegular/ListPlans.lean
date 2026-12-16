module

public import Conjectures.MajorityRegular.ListPrices

/-!
# Integer certificates for four ranges of intersection sizes
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset

def denom : ℕ := Nat.factorial 80

/-- Transfer coefficients over 80!, used only for the last row. -/
def raw : ℕ → ℕ
  | 0 => 0
  | j+1 => (denom + j * (2 * raw j)) / (80-j)

def rawStep (j : ℕ) : Bool :=
  decide (raw j ≤ raw 40) && decide (denom + j * (2 * raw j) = (80-j) * raw (j+1))

/-- Width interval, payments in ten-thousandths at depths 0, 5, 15,
and shares in thousandths at shifted hit counts 37 and 38. -/
structure Plan where
  lo : ℕ
  hi : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ

def narrow : Plan := ⟨0,10,20060,81710,117120,14,40⟩
def medium : Plan := ⟨11,19,20430,78780,130770,0,22⟩
def wide : Plan := ⟨20,29,20720,76690,146780,0,4⟩
def broad : Plan := ⟨30,79,25800,68780,179870,0,0⟩

def cash (p : Plan) (k : ℕ) : ℕ :=
  if k = 15 then p.a else if k = 10 then p.b else if k = 0 then p.c else 0

def splitAt (p : Plan) (k j : ℕ) : ℕ :=
  if j + (14-k) < 37 then 0 else if j + (14-k) = 37 then p.u else
    if j + (14-k) = 38 then p.v else 1000

def share (p : Plan) (k j f : ℕ) : ℕ := min f (f * splitAt p k j / 1000)

/-- Guaranteed transfer, rounded down. At depth d = 14 - k, the
current row k+1 uses 65+k sites and the next row k uses one fewer. -/
def grid (p : Plan) : ℕ → ℕ → ℕ
  | 0, _ => cash p 0
  | k+1, j =>
    let a := grid p k (j-1)
    let b := grid p k j
    cash p (k+1) + (j * (3*a - 2 * share p k (j-1) a) +
      (65+k-j-p.hi) * share p k j b) / (65+k)

/-- Cost rounded up, allowing at least lo - d remaining common sites. -/
def tariff (p : Plan) : ℕ → ℕ
  | 0 => cash p 0
  | k+1 => cash p (k+1) +
    (26 * (790 - (p.lo - (14-k))) * tariff p k + 19749) / 19750

def valid (p : Plan) : Bool :=
  decide (tariff p 15 ≤ 332000) &&
  checkBelow (fun j => decide (800000 * raw (j+1) ≤ grid p 15 j * denom)) 40

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem plan_check : checkBelow rawStep 40 = true ∧ valid narrow = true ∧
    valid medium = true ∧ valid wide = true ∧ valid broad = true := by decide +kernel

noncomputable section

def g (j : ℕ) : ℝ := if j ≤ 40 then (raw j : ℝ) / denom else 0
def H : ℝ := (raw 40 : ℝ) / denom

lemma last_shift : Shift 80 40 g H := by
  have hs : (0:ℝ) < denom := by exact_mod_cast Nat.factorial_pos 80
  have step (j : ℕ) (hj : j < 40) :
      raw j ≤ raw 40 ∧ denom + j * (2 * raw j) = (80-j) * raw (j+1) := by
    simpa only [rawStep,Bool.and_eq_true,decide_eq_true_eq] using checked plan_check.1 hj
  constructor
  · intro j
    unfold g H
    split
    next hj =>
      have le : raw j ≤ raw 40 := by
        rcases hj.eq_or_lt with h'|h'
        · rw [h']
        · exact (step j h').1
      exact ⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast le) hs.le⟩
    next => exact ⟨le_rfl,by positivity⟩
  · intro j hj
    have e := Nat.cast_inj (R := ℝ) |>.mpr (step j hj).2
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e
    simp only [rate,g,ite_eq_left (show j ≤ 40 by omega),ite_eq_left (show j+1 ≤ 40 by omega)]
    field_simp
    linarith only [e]
  · intro j hj
    simp [g,not_le.mpr hj]

theorem select_plan (w : ℕ) (hw : w ≤ 79) :
    ∃ p : Plan, p.lo ≤ w ∧ w ≤ p.hi ∧ valid p = true := by
  obtain ⟨_,a,b,c,d⟩ := plan_check
  by_cases h : w ≤ 10
  · exact ⟨narrow,Nat.zero_le _,h,a⟩
  by_cases h' : w ≤ 19
  · exact ⟨medium,show 11 ≤ w by omega,h',b⟩
  by_cases h'' : w ≤ 29
  · exact ⟨wide,show 20 ≤ w by omega,h'',c⟩
  exact ⟨broad,show 30 ≤ w by omega,hw,d⟩

def G (p : Plan) (k j : ℕ) : ℝ := grid p k j
def M (p : Plan) (k j : ℕ) : ℝ := share p k j (grid p k j)

lemma Gnn (p : Plan) (k j : ℕ) : 0 ≤ G p k j := Nat.cast_nonneg _
lemma Mnn (p : Plan) (k j : ℕ) : 0 ≤ M p k j := Nat.cast_nonneg _
lemma Mle (p : Plan) (k j : ℕ) : M p k j ≤ G p k j :=
  Nat.cast_le.mpr (min_le_left _ _)

lemma initial {p : Plan} (hp : valid p = true) (j : ℕ) :
    800000 * g (j+1) ≤ G p 15 j := by
  by_cases hj : j < 40
  · have h := checked (Bool.and_eq_true _ _ |>.mp hp).2 hj
    simp only [decide_eq_true_eq] at h
    have e := Nat.cast_le (α := ℝ) |>.mpr h
    simp only [Nat.cast_mul,Nat.cast_ofNat] at e
    have hs : (0:ℝ) < denom := by exact_mod_cast Nat.factorial_pos 80
    rw [g,ite_eq_left (show j+1 ≤ 40 by omega),← mul_div_assoc]
    exact (div_le_iff₀ hs).mpr e
  · rw [last_shift.stop _ (by omega : 40 < j+1),mul_zero]
    exact Gnn _ _ _

lemma limit {p : Plan} (hp : valid p = true) : (tariff p 15 : ℝ) ≤ 10000 * factor := by
  have h : tariff p 15 ≤ 332000 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hp).1
  norm_num [factor]
  exact_mod_cast h

lemma grid_step (p : Plan) (k j : ℕ) :
    ((65+k : ℕ) : ℝ) * G p (k+1) j ≤ ((65+k : ℕ) : ℝ) * cash p (k+1) +
      j * (3 * G p k (j-1) - 2 * M p k (j-1)) + ((65+k-j-p.hi : ℕ) : ℝ) * M p k j := by
  let a := grid p k (j-1)
  let r := share p k (j-1) a
  have he : 2*r ≤ 3*a := by
    have : r ≤ a := min_le_left _ _
    omega
  have h : (65+k) * grid p (k+1) j ≤ (65+k) * cash p (k+1) + j * (3*a - 2*r) +
      (65+k-j-p.hi) * share p k j (grid p k j) := by
    rw [grid,Nat.mul_add,add_assoc]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have e := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_mul,Nat.cast_sub he,Nat.cast_ofNat,Nat.cast_add] at e
  unfold G M
  simp only [Nat.cast_add,Nat.cast_ofNat]
  exact e

lemma tariff_step (p : Plan) {k w : ℕ} (hk : k < 15) (hw : w ≤ 65+k)
    (hl : p.lo ≤ w + (14-k)) :
    ((65+k : ℕ) : ℝ) * cash p (k+1) + (tariff p k : ℝ) * L *
      (((65+k : ℕ) : ℝ) - w + w * rho) ≤ ((65+k : ℕ) : ℝ) * tariff p (k+1) := by
  let r := p.lo - (14-k)
  have hr : r ≤ w := by unfold r; omega
  have h : 19750 * cash p (k+1) + 26 * (790-r) * tariff p k ≤ 19750 * tariff p (k+1) := by
    rw [tariff,Nat.mul_add]
    apply Nat.add_le_add_left
    let a := 26 * (790-r) * tariff p k
    change a ≤ 19750 * ((a+19749)/19750)
    omega
  have e := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (show r ≤ 790 by omega),Nat.cast_ofNat] at e
  have ne : (((65+k : ℕ) : ℝ)) * r ≤ 79 * (w : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (show 65+k ≤ 79 by omega) hr)
  have en := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (65+k) (α := ℝ))
  have ep := mul_le_mul_of_nonneg_right ne (Nat.cast_nonneg (tariff p k) (α := ℝ))
  unfold L rho
  linarith only [en,ep]

end
end RegularMajority.ListBound
