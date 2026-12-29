import StarSharpPair

/-! # Two consecutive factors in the reciprocal estimate -/

namespace Stars.Extras.Sharp

variable {q j i h n s a A B u v u' v' : ℕ} {G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}

/-- For u/v = 1+x this says 1+1/x ≥ A/B. -/
def Gain (A B u v : ℕ) : Prop := A*u ≤ A*v+B*u

/-- Include the comparison from a single omission as well. -/
def Level (G : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (q j A B : ℕ) : Prop :=
  Gain A B q j ∧ ∀ {h n s}, Path q G j h n s → Gain A B (num q j h n s) (den h s)

theorem Gain.weaken (g : Gain A B u' v') (pos : 0 < u') (le : u*v' ≤ u'*v) :
    Gain A B u v := by
  unfold Gain at *
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [Nat.mul_le_mul_left A le, Nat.mul_le_mul_right u g]

theorem single (st : Step q j h n 1) : j*num q j h n 1 ≤ q*den h 1 := by
  unfold num den
  have many := st.many
  have width := st.width
  linarith only [st.one rfl, Nat.mul_le_mul_left (n-(h+q+j)) (show j ≤ h by omega),
    congrArg (fun b => h*b) (show n = h+q+j+(n-(h+q+j)) by omega)]

private theorem advance (hj : 1 ≤ j) (pos : 0 < u')
    (g : Gain (A*pair q (j-1) a) B u' v')
    (le : 2*u*u'+(q+j+a)*u*v' ≤ (q+j+a+2)*v*u') :
    Gain (A*pair q j a) B u v := by
  unfold Gain pair at *
  rw [show q+(j-1)+a+1 = q+j+a by omega, show q+(j-1)+a+2 = q+j+a+1 by omega] at g
  apply Nat.le_of_mul_le_mul_right _ pos
  linarith only [Nat.mul_le_mul_left (A*(q+j+a+1)) le, Nat.mul_le_mul_right u g]

theorem positive_num (hq : 0 < q) (fit : Fit q j h n s) : 0 < num q j h n s := by
  have many := fit.many
  exact Nat.lt_of_lt_of_le (Nat.mul_pos fit.ps (show 0 < n by omega)) (Nat.le_add_right _ _)

/-- The row step multiplies the reciprocal bound by (q+j+a+2)/(q+j+a).
The factors telescope, leaving just the product at the two endpoints. -/
theorem march (hq : 0 < q) (lo : q < 3*(i+1)) (start : Level G q i A B)
    (cost : ∀ {j h n s}, i < j → Step q j h n s → G q j h n s → Path q G j h n s → 2 ≤ s →
      2*num q j h n s ≤ 2*den h s + (q+j+a)*s^2)
    (hi : i ≤ j) : Level G q j (A*pair q j a) (B*pair q i a) := by
  induction j, hi using Nat.le_induction with
  | base =>
    have scale {u v} (g : Gain A B u v) : Gain (A*pair q i a) (B*pair q i a) u v := by
      unfold Gain at *
      linarith only [Nat.mul_le_mul_right (pair q i a) g]
    exact ⟨scale start.1, fun path => scale (start.2 path)⟩
  | succ j ij prev =>
    have ghost : Gain (A*pair q (j+1) a) (B*pair q i a) q (j+1) := by
      refine advance (by omega) hq (v' := j) prev.1 ?_
      linarith only [Nat.mul_le_mul_left q (show 2*q ≤ q+(j+1)+a+2*(j+1) by omega)]
    refine ⟨ghost, ?_⟩
    intro h n s path
    generalize eq : j+1 = k at path ⊢
    induction path with
    | base => omega
    | mono fit extra child score prior ih =>
      exact (ih eq).weaken (positive_num hq child) score
    | @row k h n s h' n' s' st extra child cut count small score prior ih =>
      subst k
      by_cases one : s = 1
      · subst s
        exact ghost.weaken hq (by rw [Nat.mul_comm _ (j+1)]; exact single st)
      have ps := st.ps
      have bound := cost (by omega) st extra (.row st extra child cut count small score prior) (by omega)
      refine advance (by omega) (positive_num hq child) (prev.2 prior) ?_
      unfold den at bound ⊢
      linarith only [Nat.mul_le_mul_right (num q (j+1-1) h' n' s') bound,
        Nat.mul_le_mul_left ((q+(j+1)+a)*h') score,
        congrArg (fun b => (q+(j+1)+a)*num q (j+1-1) h' n' s'*s*b) cut]

end Stars.Extras.Sharp
