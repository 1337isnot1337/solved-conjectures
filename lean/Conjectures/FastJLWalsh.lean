import Conjectures.FastJLButterfly

/-! Recursive Walsh gates of arbitrary power-of-two order. -/
namespace FastJL
open Finset Real
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {A : Rotation I}
def Flat (A : Rotation I) := ∀ (x : V I) i, √(Fintype.card I:ℝ) * |A.act x i| ≤ l1 x

def double (A : Rotation I) := (A.copies Bool).seq (butterfly I)

theorem Flat.double (h : Flat A) : Flat (FastJL.double A) := by
  intro x a
  let y := (A.copies Bool).act x
  change √(Fintype.card (Bool × I):ℝ) * |twin y a| ≤ _
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,
    sqrt_mul (by norm_num),mul_comm (√2),mul_assoc]
  refine (mul_le_mul_of_nonneg_left (twin_size y a) (sqrt_nonneg _)).trans ?_
  rw [mul_add,l1,Fintype.sum_prod_type,Fintype.sum_bool]
  exact add_le_add (h (fun i => x (true,i)) a.2) (h (fun i => x (false,i)) a.2)

theorem double_size (h : A.cost ≤ 3*n*(Fintype.card I:ℝ)) :
    (double A).cost ≤ 3*(↑(n+1 : ℕ))*(Fintype.card (Bool × I):ℝ) := by
  change (Fintype.card Bool:ℝ)*A.cost + 3*(Fintype.card (Bool × I):ℝ) ≤ _
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_succ]
  linarith

theorem walsh (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (A : Rotation I), Fintype.card I = 2^n ∧
      Flat A ∧ A.cost ≤ 3*n*(Fintype.card I:ℝ) := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,Rotation.ident _,by simp,?_,by simp [Rotation.ident]⟩
    intro x i
    cases i
    simp [Rotation.ident,l1]
  | succ n ih =>
    obtain ⟨J,f,H,hc,h,h₁⟩ := ih
    exact ⟨Bool × J,inferInstance,double H,
      by rw [Fintype.card_prod,Fintype.card_bool,hc,pow_succ'],h.double,double_size h₁⟩

end
end FastJL
