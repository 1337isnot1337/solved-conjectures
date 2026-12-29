import StarSharpDefs

/-! # The scalar bound for two nested selections

At shift two use the strict bound obtained from the shift-one
restriction. For each subsequent shift, the quantity (q+j) num / den
is bounded by its value after restriction, where j is the shift minus one.
-/

namespace Stars.Extras.Sharp

variable {q j h n s : ℕ}

/-- The shift-two estimate after clearing denominators. The incidence
inequality forces q ≥ E+2. For q ≥ 3 use the two nonnegative differences
h−(q+1+E+2s) and s−(E+2). -/
private theorem initial_bound {E : ℕ}
    (lower : q+1+E+2*s ≤ h) (heavy : h*(E+1) ≤ s*(q+1+E)) :
    (q+1)*(s*(h+q+1+E)+E) ≤ 2*q*(s*h) := by
  have gap : E+2 ≤ q := by
    by_contra! little
    have cap := Nat.mul_le_mul_left s (show q+1+E ≤ 2*(E+1) by omega)
    have hs : h ≤ 2*s := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < E+1 by omega)
      exact (heavy.trans cap).trans_eq (by ac_rfl)
    omega
  by_cases eq : q = 2
  · subst q
    have zero : E = 0 := by omega
    subst E
    have bound := Nat.mul_le_mul_left s (show 3*(h+3) ≤ 4*h by omega)
    linarith only [bound]
  have pos : 1 ≤ s := by
    by_contra! tiny
    rw [show s = 0 by omega, zero_mul] at heavy
    have := Nat.le_mul_of_pos_right h (show 0 < E+1 by omega)
    omega
  have small : E+2 ≤ s := by
    have lt := Nat.mul_lt_mul_of_pos_right (show q+1+E < h by omega)
      (show 0 < E+1 by omega)
    rw [Nat.mul_comm s _] at heavy
    have := Nat.lt_of_mul_lt_mul_left (lt.trans_le heavy)
    omega
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ q by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
  linarith only [Nat.mul_le_mul_left ((2+a)*(2+b)) lower,
    Nat.mul_le_mul_left (3+a+1+2*(2+b)) small,
    Nat.zero_le (b*b), Nat.zero_le (a*b*b), Nat.zero_le (a*b), Nat.zero_le a]

private theorem initial_step (step : Step q 1 h n s) (extra : Nested q 1 h n s) :
    (q+1)*num q 1 h n s ≤ 2*q*den h s := by
  have many := step.many
  have strict := extra rfl
  let E := n-(h+q+1)
  have lower : q+1+E+2*s ≤ h := by unfold E; omega
  have heavy : h*(E+1) ≤ s*(q+1+E) := by
    rw [show q+1+E = n-h by unfold E; omega]
    exact step.heavy
  have goal := initial_bound lower heavy
  rw [show h+q+1+E = n by unfold E; omega] at goal
  exact goal

/-- The inequality for a heavy column gives h ≤ s(q+j). After
the restriction this yields (q+j)h' ≤ (q+j−1)h. -/
private theorem restrict_width {h' : ℕ} (step : Step q j h n s) (cut : h'+s=h) :
    (q+j)*h' ≤ (q+(j-1))*h := by
  have many := step.many
  have heavy := step.heavy
  have small := Nat.mul_le_mul_right (n-(h+q+j)) step.sh
  rw [show n-h = q+j+(n-(h+q+j)) by omega] at heavy
  have hs : h ≤ s*(q+j) := by linarith only [heavy,small]
  have hj := step.hj
  have prev : q+j = q+(j-1)+1 := by omega
  linarith only [hs, Nat.mul_le_mul_left (q+j) cut.le, Nat.mul_le_mul_right h prev.le]

/-- During a row restriction, the ratio weighted by q+j can only increase. -/
theorem transfer {q j h n s h' n' s' : ℕ} (st : Step q j h n s)
    (_child : Fit q (j-1) h' n' s') (cut : h'+s=h) (_count : n'+1=n)
    (score : num q j h n s * s' ≤ num q (j-1) h' n' s' * s) :
    (q+j)*num q j h n s*den h' s' ≤ (q+(j-1))*num q (j-1) h' n' s'*den h s := by
  unfold den
  linarith only [Nat.mul_le_mul_left ((q+j)*h') score,
    Nat.mul_le_mul_left (num q (j-1) h' n' s' * s) (restrict_width st cut)]

/-- Pass a weighted ratio bound through a comparison of positive denominators. -/
theorem grow {A B u v w t M : ℕ} (hp : 0 < t) (h : A*u*t ≤ B*w*v) (ht : B*w ≤ M*t) :
    A*u ≤ M*v := by
  apply Nat.le_of_mul_le_mul_right _ hp
  exact h.trans (by rw [mul_right_comm M]; exact Nat.mul_le_mul_right v ht)

private theorem path_fit (path : Path q Nested j h n s) : Fit q j h n s := by
  cases path with
  | base fit _ => exact fit
  | mono fit _ _ _ _ => exact fit
  | row step _ _ _ _ _ _ _ => exact step.toFit

private theorem nested_growth (path : Path q Nested j h n s) (hj : 1 ≤ j) :
    (q+j)*num q j h n s ≤ 2*q*den h s := by
  induction path with
  | base => omega
  | @mono j h n s h' n' s' fit extra child score prior ih =>
    have pos : 0 < den h' s' := Nat.mul_pos child.ps (child.ps.trans child.sh)
    refine grow pos ?_ (ih hj)
    simpa only [mul_assoc] using Nat.mul_le_mul_left (q+j) score
  | @row j h n s h' n' s' step extra child cut count small score prior ih =>
    by_cases eq : j = 1
    · subst j
      exact initial_step step extra
    have pos : 0 < den h' s' := Nat.mul_pos child.ps (child.ps.trans child.sh)
    exact grow pos (transfer step child cut count score) (ih (by omega))

/-- A sequence of failed nested selections cannot start at shift q+1 or higher. -/
theorem nested {q j h n s : ℕ} (hq : 0 < q) (path : Path q Nested j h n s) (hj : q ≤ j) :
    False := by
  have bound := nested_growth path (by omega)
  have fit := path_fit path
  have many := fit.many
  have strict : den h s < num q j h n s :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (show h < n by omega) fit.ps) (Nat.le_add_right _ _)
  have scaled := Nat.mul_lt_mul_of_pos_left strict (show 0 < 2*q by omega)
  have eased := Nat.mul_le_mul_right (num q j h n s) (show 2*q ≤ q+j by omega)
  exact scaled.not_ge (eased.trans bound)

end Stars.Extras.Sharp
