module

public import Conjectures.MajorityRegular.ListPrices

/-!
# Integer certificates by intersection size
-/

@[expose] public section

namespace RegularMajority.ListBound
open Finset

/-! ## Integer transfer for a single conflicting occurrence

A plan gives an upper bound on width, three payments in 1/10000 units,
and reserves in thousandths at shifted levels s-6 through s-2. The index
k counts steps remaining. In a step from k+1 to k the depth is 13-k.
-/

structure Plan where
  hi : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  reserve6 : ℕ
  reserve5 : ℕ
  reserve4 : ℕ
  reserve3 : ℕ
  reserve2 : ℕ

/-- Place the continuation inside the branches so widths with identical
plans share the same grid computation in the kernel. -/
def usePlan (m w : ℕ) (f : Plan → Bool) : Bool :=
  if m = 77 then
    if w ≤ 5 then f ⟨5,22100,72600,119000,0,0,14,316,624⟩
    else if w ≤ 16 then f ⟨16,28600,63000,145000,0,0,0,0,281⟩
    else f ⟨76,45000,38700,210200,0,0,0,0,0⟩
  else if m = 78 then
    if w = 0 then f ⟨0,20720,77100,98500,30,137,405,989,956⟩
    else if w ≤ 2 then f ⟨2,20920,75580,103200,0,46,242,745,850⟩
    else if w ≤ 5 then f ⟨5,21190,74150,110050,0,0,91,469,711⟩
    else if w ≤ 10 then f ⟨10,26200,67900,121400,0,0,0,186,519⟩
    else if w ≤ 20 then f ⟨20,34800,56900,142300,0,0,0,0,237⟩
    else f ⟨77,36900,49000,193300,0,0,0,0,0⟩
  else if m = 79 then
    if w ≤ 6 then f ⟨6,28487,64457,132826,0,0,0,228,562⟩
    else if w ≤ 20 then f ⟨20,40449,48009,168281,0,0,0,0,188⟩
    else f ⟨78,61995,18381,232146,0,0,0,0,0⟩
  else
    if w ≤ 3 then f ⟨3,21588,73675,114218,38,0,116,544,758⟩
    else if w ≤ 10 then f ⟨10,26300,66759,131192,0,0,0,155,496⟩
    else if w ≤ 23 then f ⟨23,34192,55173,159624,0,0,0,0,164⟩
    else f ⟨79,48773,33767,212154,0,0,0,0,0⟩

def cash (p : Plan) (k : ℕ) : ℕ :=
  if k = 14 then p.a else if k = 9 then p.b else if k = 0 then p.c else 0

/-- The two longest rows are 2s-1 and 2s, so they determine s. -/
def threshold (m : ℕ) := (m+1)/2

/-- Only five fractional reserves are used, at depth ten. -/
def share (m : ℕ) (p : Plan) (k j z : ℕ) : ℕ :=
  let s := threshold m
  if s-1 ≤ j + (13-k) then z else if k = 3 then
    let r := if j = s-16 then p.reserve6 else if j = s-15 then p.reserve5 else if j = s-14 then p.reserve4
             else if j = s-13 then p.reserve3 else if j = s-12 then p.reserve2 else 0
    min z (z*r/1000)
  else 0

/-- The lower bound uses the original upper width even after erasures. -/
def grid (m : ℕ) (p : Plan) : ℕ → ℕ → ℕ
  | 0, _ => cash p 0
  | k+1, j =>
    let n := m-14+k
    let a := grid m p k (j-1)
    let b := grid m p k j
    cash p (k+1) + (j * (3*a - 2 * share m p k (j-1) a) +
      (n-j-p.hi) * share m p k j b) / n

/-- The upper bound keeps the exact remaining width. -/
def tariff (m : ℕ) (p : Plan) : ℕ → ℕ → ℕ
  | 0, _ => cash p 0
  | k+1, w =>
    let n := m-14+k
    let z := 131 * (200*(n-w)*tariff m p k w + 173*w*tariff m p k (w-1))
    cash p (k+1) + (z + (25000*n-1)) / (25000*n)

def valid (m w : ℕ) (p : Plan) : Bool :=
  decide (w ≤ p.hi) && decide (tariff m p 14 w ≤ 10000 * cap m) &&
  checkBelow (fun j => decide (10000 * m * raw m (j+1) ≤ grid m p 14 j * denom)) (threshold m)

def validRow (m : ℕ) := checkBelow (fun w => usePlan m w (valid m w)) m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 24000000 in
theorem plan_check : validRow 77 = true ∧ validRow 78 = true ∧
    validRow 79 = true ∧ validRow 80 = true := by decide +kernel

theorem select_plan {m w : ℕ} (hm : 77 ≤ m) (hm' : m ≤ 80) (hw : w < m) :
    ∃ p, valid m w p = true := by
  have e : validRow m = true := by
    rcases (show m = 77 ∨ m = 78 ∨ m = 79 ∨ m = 80 by omega) with rfl|rfl|rfl|rfl
    · exact plan_check.1
    · exact plan_check.2.1
    · exact plan_check.2.2.1
    · exact plan_check.2.2.2
  have h := checked e hw
  change usePlan m w (valid m w) = true at h
  unfold usePlan at h
  split_ifs at h <;> exact ⟨_,h⟩

noncomputable section
open scoped Classical

def G (m : ℕ) (p : Plan) (k j : ℕ) : ℝ := grid m p k j
def M (m : ℕ) (p : Plan) (k j : ℕ) : ℝ := share m p k j (grid m p k j)
def C (m : ℕ) (p : Plan) (k w : ℕ) : ℝ := tariff m p k w

lemma share_le (m : ℕ) (p : Plan) (k j z : ℕ) : share m p k j z ≤ z := by
  unfold share
  dsimp only
  split
  · exact le_rfl
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

lemma initial {m w : ℕ} {p : Plan} (hp : valid m w p = true) (j : ℕ) :
    10000 * m * g m (threshold m) (j+1) ≤ G m p 14 j := by
  by_cases hj : j < threshold m
  · have h := checked (Bool.and_eq_true _ _ |>.mp hp).2 hj
    simp only [decide_eq_true_eq] at h
    have e := Nat.cast_le (α := ℝ) |>.mpr h
    simp only [Nat.cast_mul,Nat.cast_ofNat] at e
    rw [g,ite_eq_left (show j+1 ≤ threshold m by omega),← mul_div_assoc]
    exact (div_le_iff₀ denom_pos).mpr e
  · rw [g,ite_eq_right (show ¬j+1 ≤ threshold m by omega),mul_zero]
    exact Nat.cast_nonneg _

lemma grid_step (m : ℕ) (p : Plan) (k j : ℕ) :
    let n := m-14+k
    (n : ℝ) * G m p (k+1) j ≤ (n : ℝ) * cash p (k+1) +
      j * (3 * G m p k (j-1) - 2 * M m p k (j-1)) + ((n-j-p.hi : ℕ) : ℝ) * M m p k j := by
  intro n
  let a := grid m p k (j-1)
  let r := share m p k (j-1) a
  have he : 2*r ≤ 3*a := by
    have : r ≤ a := share_le _ _ _ _ _
    omega
  have h : n * grid m p (k+1) j ≤ n * cash p (k+1) + j * (3*a - 2*r) +
      (n-j-p.hi) * share m p k j (grid m p k j) := by
    rw [grid,Nat.mul_add,add_assoc]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have e := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub he,Nat.cast_ofNat] at e
  unfold G M
  exact e

lemma ceil_bound (z d : ℕ) (hd : 0 < d) : z ≤ d * ((z + (d-1)) / d) := by
  have h := Nat.mod_lt (z+(d-1)) hd
  have e := Nat.mod_add_div (z+(d-1)) d
  omega

lemma tariff_step (m : ℕ) (p : Plan) (k w : ℕ) (hn : 0 < m-14+k) :
    let n := m-14+k
    (n : ℝ) * cash p (k+1) +
      (w * (C m p k (w-1) * rho) + ((n-w : ℕ) : ℝ) * C m p k w) * L ≤
        (n : ℝ) * C m p (k+1) w := by
  intro n
  have h : 25000*n * cash p (k+1) +
      131 * (200*(n-w)*tariff m p k w + 173*w*tariff m p k (w-1)) ≤
      25000*n * tariff m p (k+1) w := by
    rw [tariff,Nat.mul_add (25000*n) (cash p (k+1))]
    exact Nat.add_le_add_left (ceil_bound _ _ (Nat.mul_pos (by decide : 0 < 25000) hn)) _
  have e := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e
  unfold C rho L
  linarith only [e]

end

end RegularMajority.ListBound
