import Std

/-!
# Mixed differences of the two-layer gamma polynomials

The coefficients below use Jiahao Zhang's recurrence (arXiv:2610.33037v1,
Proposition 2.11) with both axes extended by 1. We work with integer
coefficients throughout. The identification with the poset definition
is Zhang's result and is outside this file.
-/

namespace TwoLayer

/-- Coefficient of s^k in the diagonal correction f_n. -/
def defect : Nat → Nat → Int
  | _, 0 => 1
  | 0, _ + 1 => 0
  | 1, _ + 1 => 0
  | n + 1 + 1, k + 1 => defect (n + 1) (k + 1) - defect n k

/-- Coefficient of s^k in Γ_(a,b). Both axes have polynomial 1. -/
def gamma : Nat → Nat → Nat → Int
  | _, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, 0, _ + 1 => 0
  | a + 1, b + 1, k + 1 =>
    gamma a (b + 1) (k + 1) + gamma (a + 1) b (k + 1) - gamma a b (k + 1) +
      gamma a b k - (if a = b then defect a k else 0)
termination_by a b _ => a + b

/-- The coefficient of s^k in Δ_(a,b+1). -/
def delta (a b k : Nat) : Int := gamma a (b + 1) k - gamma a b k

/-- Mixed difference in the cell with lower corner (a,b). -/
def mixed (a b k : Nat) : Int := delta (a + 1) b k - delta a b k

theorem mixed_succ (a b k : Nat) :
    mixed a b (k + 1) = gamma a b k - (if a = b then defect a k else 0) := by
  unfold mixed delta
  rw [gamma]
  omega

private def NonnegativeCells (k : Nat) : Prop := ∀ a b, 0 ≤ mixed a b k

private theorem stepRight (k : Nat) (h : NonnegativeCells k) (a b : Nat) :
    gamma a b k ≤ gamma a (b + 1) k := by
  induction a with
  | zero => cases k <;> simp [gamma]
  | succ a ih =>
    have m := h a b
    unfold mixed delta at m
    omega

private theorem stepDown (k : Nat) (h : NonnegativeCells k) (a b : Nat) :
    gamma a b k ≤ gamma (a + 1) b k := by
  induction b with
  | zero => cases k <;> cases a <;> simp [gamma]
  | succ b ih =>
    have m := h a b
    unfold mixed delta at m
    omega

private theorem entry (k : Nat) (h : NonnegativeCells k) (a b : Nat) :
    0 ≤ gamma a b k := by
  induction a with
  | zero => cases k <;> simp [gamma]
  | succ a ih => exact Int.le_trans ih (stepDown k h a b)

/-- An off-diagonal cell supplies the two terms needed to dominate f. -/
private theorem diagonal_step (k : Nat) (h : NonnegativeCells k)
    (h' : NonnegativeCells (k + 1)) (n : Nat) :
    gamma (n + 1) (n + 1) (k + 1) + gamma n n k ≤
      gamma (n + 1 + 1) (n + 1) (k + 1) := by
  have cell := mixed_succ (n + 1) n k
  rw [ite_eq_right (Nat.succ_ne_self n)] at cell
  unfold mixed delta at cell
  have h₁ := stepDown k h n n
  have h₂ := stepDown (k + 1) h' (n + 1) n
  omega

private def Dominates (k : Nat) : Prop := ∀ n,
  -gamma n n k ≤ defect n k ∧ defect n k ≤ gamma n n k

private theorem control (k : Nat) : NonnegativeCells k ∧ Dominates k := by
  induction k with
  | zero =>
    constructor
    · intro a b
      simp [mixed, delta, gamma]
    · intro n
      simp [defect, gamma]
  | succ k ih =>
    obtain ⟨cells, bounds⟩ := ih
    have next : NonnegativeCells (k + 1) := by
      intro a b
      rw [mixed_succ]
      split
      · subst b
        exact Int.sub_nonneg.mpr (bounds a).2
      · simpa using entry k cells a b
    refine ⟨next, ?_⟩
    intro n
    induction n with
    | zero => simp [gamma, defect]
    | succ n hn =>
      cases n with
      | zero =>
        rw [defect]
        have e := entry (k + 1) next (0 + 1) (0 + 1)
        omega
      | succ n =>
        have step := diagonal_step k cells next n
        have tail := stepRight (k + 1) next (n + 1 + 1) (n + 1)
        have small := bounds n
        rw [defect]
        omega

theorem mixed_nonneg (a b k : Nat) : 0 ≤ mixed a b k :=
  (control k).1 a b

theorem gamma_nonneg (a b k : Nat) : 0 ≤ gamma a b k :=
  entry k (control k).1 a b

theorem delta_nonneg (a b k : Nat) : 0 ≤ delta a b k :=
  Int.sub_nonneg.mpr (stepRight k (control k).1 a b)

private theorem defect_zero (a k : Nat) (h : a ≤ k + 1) :
    defect a (k + 1) = 0 := by
  induction a using Nat.strongRecOn generalizing k with
  | ind a ih =>
    match a with
    | 0 | 1 => simp [defect]
    | n + 2 =>
      cases k with
      | zero => omega
      | succ k =>
        rw [defect, ih (n + 1) (by omega) (k + 1) (by omega),
            ih n (by omega) k (by omega)]
        rfl

private theorem gamma_zero (a b k : Nat)
    (h : a ≤ k ∨ b ≤ k ∨ (a = k + 1 ∧ b = k + 1)) :
    gamma a b (k + 1) = 0 := by
  induction a generalizing b k with
  | zero => simp [gamma]
  | succ a ih =>
    induction b generalizing k with
    | zero => simp [gamma]
    | succ b jb =>
      rw [gamma, ih (b + 1) k (by omega), jb k (by omega), ih b k (by omega)]
      cases k with
      | zero =>
        have e : a = b := by omega
        simp [gamma, defect, e]
      | succ k =>
        rw [ih b k (by omega)]
        split
        · rw [defect_zero a k (by omega)]
          rfl
        · rfl

/-- Off the diagonal the mixed difference is just a shifted entry. -/
theorem mixed_off_diag (a b k : Nat) (h : a ≠ b) :
    mixed a b (k + 1) = gamma a b k := by
  simp [mixed_succ, h]

private theorem lift_positive (a b k : Nat) (ha : k ≤ a) (hb : k ≤ b)
    (hs : k < a ∨ k < b)
    (ih : ∀ i j, k ≤ i → k ≤ j → (k = 0 ∨ k < i ∨ k < j) → 0 < gamma i j k) :
    0 < delta (a + 1) b (k + 1) := by
  by_cases e : a = b
  · subst b
    cases a with
    | zero => omega
    | succ a =>
      have prev := mixed_off_diag a (a + 1) k (by omega)
      have pos := ih a (a + 1) (by omega) (by omega) (by omega)
      have base := delta_nonneg a (a + 1) (k + 1)
      have step := mixed_nonneg (a + 1) (a + 1) (k + 1)
      unfold mixed at prev step
      omega
  · have step := mixed_off_diag a b k e
    have pos := ih a b ha hb (by omega)
    have base := delta_nonneg a b (k + 1)
    unfold mixed at step
    omega

private theorem gamma_positive (k a b : Nat) (ha : k ≤ a) (hb : k ≤ b)
    (hs : k = 0 ∨ k < a ∨ k < b) : 0 < gamma a b k := by
  induction k generalizing a b with
  | zero => simp [gamma]
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        have step := lift_positive a b k (by omega) (by omega) (by omega) ih
        have base := gamma_nonneg (a + 1) b (k + 1)
        unfold delta at step
        omega

theorem gamma_pos_iff (a b k : Nat) :
    0 < gamma a b k ↔ k ≤ a ∧ k ≤ b ∧ (k = 0 ∨ k < a ∨ k < b) := by
  constructor
  · intro h
    cases k with
    | zero => omega
    | succ k =>
      by_cases u : a ≤ k ∨ b ≤ k ∨ (a = k + 1 ∧ b = k + 1)
      · rw [gamma_zero a b k u] at h
        omega
      · omega
  · exact fun ⟨ha, hb, hs⟩ => gamma_positive k a b ha hb hs

/-- Exact support of Δ_(a,b+1), including the exceptional zero Δ_(1,1). -/
theorem delta_pos_iff (a b k : Nat) :
    0 < delta a b k ↔ 0 < k ∧ k ≤ a ∧ k ≤ b + 1 ∧ (k < a ∨ k < b + 1) := by
  cases k with
  | zero => simp [delta, gamma]
  | succ k =>
    constructor
    · intro h
      have base := gamma_nonneg a b (k + 1)
      unfold delta at h
      have g := (gamma_pos_iff a (b + 1) (k + 1)).mp (by omega)
      omega
    · intro h
      cases a with
      | zero => omega
      | succ a =>
        exact lift_positive a b k (by omega) (by omega) (by omega) (gamma_positive k)

/-- In positive degrees even the preceding entry dominates the correction. -/
theorem correction_bound (n k : Nat) :
    -gamma (n + 1) n (k + 1) ≤ defect (n + 1) (k + 1) ∧
    defect (n + 1) (k + 1) ≤ gamma (n + 1) n (k + 1) := by
  cases n with
  | zero =>
    rw [defect]
    have h := gamma_nonneg (0 + 1) 0 (k + 1)
    omega
  | succ n =>
    have step := diagonal_step k (control k).1 (control (k + 1)).1 n
    have h₁ := (control (k + 1)).2 (n + 1)
    have h₂ := (control k).2 n
    rw [defect]
    omega

/-- The cell ending at (n+1,n+1) is supported in degrees 2 through n. -/
theorem mixed_diag_pos_iff (n k : Nat) :
    0 < mixed n n k ↔ 2 ≤ k ∧ k ≤ n := by
  cases k with
  | zero => simp [mixed, delta, gamma]
  | succ k =>
    rw [mixed_succ, ite_eq_left rfl]
    cases k with
    | zero => simp [gamma, defect]
    | succ k =>
      by_cases h : k + 1 + 1 ≤ n
      · cases n with
        | zero => omega
        | succ n =>
          have d := (delta_pos_iff (n + 1) n (k + 1)).mpr (by omega)
          unfold delta at d
          have c := correction_bound n k
          omega
      · rw [defect_zero n k (by omega), gamma_zero n n k (by omega)]
        omega

theorem mixed_off_diag_pos_iff (a b k : Nat) (h : a ≠ b) :
    0 < mixed a b k ↔ 0 < k ∧ k ≤ a + 1 ∧ k ≤ b + 1 := by
  cases k with
  | zero => simp [mixed, delta, gamma]
  | succ k =>
    rw [mixed_off_diag a b k h, gamma_pos_iff]
    omega

/-- Enlarging the first layer weakly increases every coefficient of the increment. -/
theorem delta_mono {p a : Nat} (ha : p ≤ a) (b k : Nat) : delta p b k ≤ delta a b k := by
  induction ha with
  | refl => exact Int.le_refl _
  | @step a _ ih =>
    have h := mixed_nonneg a b k
    unfold mixed at h
    exact Int.le_trans ih (Int.sub_nonneg.mp h)

/-- Coefficientwise supermodularity on arbitrary rectangles. -/
theorem supermodular {p q a b : Nat} (ha : p ≤ a) (hb : q ≤ b) (k : Nat) :
    gamma p b k + gamma a q k ≤ gamma a b k + gamma p q k := by
  induction hb with
  | refl => omega
  | @step b _ ih =>
    have h := delta_mono ha b k
    unfold delta at h
    change gamma p (b + 1) k + gamma a q k ≤ gamma a (b + 1) k + gamma p q k
    omega

end TwoLayer
