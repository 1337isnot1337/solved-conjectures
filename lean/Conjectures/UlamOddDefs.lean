import Conjectures.UlamSupportLemma
import Conjectures.UlamGreedy

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

/-- The parameters for two systems of fixed odd uniformity. -/
def arity (d : ℕ) := 2*d+1

def Uniform (r : ℕ) (A : System V) : Prop := ∀ e ∈ A, e.card = r

def Inputs (d : ℕ) (H : Fin 2 → System V) (m : ℕ) : Prop :=
  ∀ i, Uniform (arity d) (H i) ∧ (H i).card = m

def Order (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (∀ ⦃m : ℕ⦄ (H : Fin 2 → System (Fin n)), Inputs d H m →
      ∃ r, Split H r ∧ (r:ℝ) ≤ C * f n) ∧
    ∃ (m : ℕ) (H : Fin 2 → System (Fin n)), Inputs d H m ∧
      ∀ r, Split H r → c * f n ≤ r

def rate (d : ℕ) (n : ℝ) :=
  n^((d:ℝ)+d/(arity d:ℝ)) / (log n)^(((d:ℝ)+1)/(arity d:ℝ))

def scale (d n m : ℕ) : ℝ := ((m:ℝ)/(n:ℝ)^d)^(1/((d:ℝ)+1))

def denom (d n : ℕ) (t : ℝ) := 1+max 0 (log (n*log n/t^(arity d)))

def twoRate (d n m : ℕ) : ℝ :=
  1 + (m:ℝ)^2/(n:ℝ)^(arity d) + scale d n m*log n/denom d n (scale d n m)

def Lower (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin 2 → System (Fin n)},
    Inputs d H m → 0 < m → ∃ F, Piece H F ∧ c*twoRate d n m ≤ F.card

def Examples (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n.choose (arity d) →
    ∃ H : Fin 2 → System (Fin n), Inputs d H m ∧
      ∀ F, Piece H F → (F.card:ℝ) ≤ C*twoRate d n m

def alpha (d : ℕ) : ℝ := 1/(20*(arity d:ℝ))
def eps (d : ℕ) : ℝ := alpha d/(1000*(arity d:ℝ))

def Middle (d n : ℕ) (t : ℝ) := (n:ℝ)^(1/(arity d:ℝ)-eps d) ≤ t ∧
  t^(arity d) ≤ n*log n

def Intermediate (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin 2 → System (Fin n)} {t : ℝ},
    Inputs d H m → 0 < m → t = scale d n m → Middle d n t →
    ∃ F, Piece H F ∧ c*t*log n/denom d n t ≤ F.card

theorem denom_one (d n : ℕ) (t : ℝ) : 1 ≤ denom d n t :=
  le_add_of_nonneg_right (le_max_left _ _)

end
end Ulam.Odd
