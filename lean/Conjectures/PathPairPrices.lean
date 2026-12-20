import Conjectures.PCFProbTail

/-! A nonlinear cost for an integral route assignment. Removing one
visit earns its current credit. Adding one costs a factor exp λ more. -/

namespace PathPair.Price
open Real Finset
noncomputable section

def credit (t : ℝ) (C l : ℕ) := 2 * exp (t * ((l : ℝ) - C))

def toll (t : ℝ) (C l : ℕ) := exp t * credit t C l

def potential (t : ℝ) (C l : ℕ) := ∑ k ∈ range l, toll t C k

theorem credit_pos (t : ℝ) (C l : ℕ) : 0 < credit t C l := by
  unfold credit
  positivity

theorem toll_pos (t : ℝ) (C l : ℕ) : 0 < toll t C l :=
  mul_pos (exp_pos _) (credit_pos _ _ _)

theorem next_credit (t : ℝ) (C l : ℕ) : credit t C (l+1) = toll t C l := by
  rw [credit,toll,credit,mul_left_comm,← exp_add,Nat.cast_add,Nat.cast_one]
  congr 2
  ring

theorem step (t : ℝ) (C l : ℕ) :
    potential t C (l+1) = potential t C l + toll t C l :=
  sum_range_succ _ _

theorem increment {t : ℝ} (hl : 0 < t) (C l : ℕ) :
    credit t C l ≤ toll t C l :=
  le_mul_of_one_le_left (credit_pos _ _ _).le (one_le_exp_iff.mpr hl.le)

theorem full {t : ℝ} (hl : 0 < t) {C l : ℕ} (h : C ≤ l) :
    2 ≤ credit t C l := by
  apply le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
  exact one_le_exp_iff.mpr (mul_nonneg hl.le (sub_nonneg.mpr (Nat.cast_le.mpr h)))

/-- Only the prices of resources strictly below their capacity margin
can contribute a positive error. -/
theorem underload {t ρ κ : ℝ} (hl : 0 < t) (hk : 0 < κ)
    (he : ρ * exp t ≤ 1 - κ) {B C : ℕ} (hb : B ≤ C) (l : ℕ) :
    ρ * C * toll t C l ≤
      (l:ℝ) * credit t C l + 2*C*exp (-(t*κ)*B) := by
  have add : (ρ*exp t)*(C:ℝ) ≤ (1-κ)*C :=
    mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
  have hc := (credit_pos t C l).le
  rw [toll]
  by_cases h : (1-κ)*(C:ℝ) ≤ l
  · have h₁ := mul_le_mul_of_nonneg_right (add.trans h) hc
    linarith only [h₁,show 0 ≤ 2*(C:ℝ)*exp (-(t*κ)*B) by positivity]
  have ub : credit t C l ≤ 2*exp (-(t*κ)*B) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply exp_le_exp.mpr
    have hcast : (B:ℝ) ≤ C := by exact_mod_cast hb
    linarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h) hl,
      mul_le_mul_of_nonneg_left hcast (mul_pos hl hk).le]
  have small : (ρ*exp t)*(C:ℝ) ≤ C := add.trans (by
    linarith only [mul_nonneg hk.le (Nat.cast_nonneg (α:=ℝ) C)])
  linarith only [mul_le_mul_of_nonneg_right small hc,
    mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg (α:=ℝ) C),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) hc]

variable {I X Y V : Type} {r : ℕ}

/-- The bill for the resources traversed on a route, capped at one. -/
def clipped (R : X → Y → Finset I) (p : I → ℝ) (x : X) (y : Y) : ℝ :=
  min 1 (∑ i ∈ R x y, p i)

def prices {M : ℕ} (t : ℝ) (C : I → ℕ) (z : I → Fin (M+1)) (i : I) :=
  toll t (C i) (z i).val

def test {M : ℕ} (R : X → Y → Finset I) (t : ℝ) (C : I → ℕ) (z : I → Fin (M+1)) :
    X → Y → ℝ := clipped R (prices t C z)

/-- The number of visits to a port in a list system, with multiplicity. -/
def visits [Fintype V] [DecidableEq X] (L : V → Fin r → X) (x : X) : ℕ :=
  (univ.filter (fun t : V × Fin r => L t.1 t.2 = x)).card

def excluded [Fintype V] [DecidableEq X] (L : V → Fin r → X) (D : ℕ) : Finset V := by
  classical
  exact univ.filter fun v => ∃ j, D < visits L (L v j)

/-- Simultaneously for all possible load vectors, a small exceptional
set at each end explains all failures of the two-list bound. -/
def Good [Fintype V] [Fintype X] [Fintype Y]
    (R : X → Y → Finset I) (C : I → ℕ) (M : ℕ) (t δ : ℝ)
    (L : V → Fin r → X) (K : V → Fin r → Y) : Prop :=
  ∀ z : I → Fin (M+1), ∃ A B : Finset V,
    (A.card:ℝ) ≤ δ*Fintype.card V ∧ (B.card:ℝ) ≤ 2*δ*Fintype.card V ∧
    ∀ a ∉ A, ∀ b ∉ B,
      PCF.avg (fun ij : Fin r × Fin r => test R t C z (L a ij.1) (K b ij.2)) ≤
        PCF.avg (fun xy : X × Y => test R t C z xy.1 xy.2) + 3*δ

end
end PathPair.Price
