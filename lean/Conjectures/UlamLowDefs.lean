import Conjectures.UlamMomentRaw
import Conjectures.UlamColorCosts

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ}

abbrev Side (n : ℕ) := Finset (Fin 3 → Fin n)

abbrev Tuple (S : Fin k → Side n) := ∀ i, ↥(S i)

structure Caps (S : Fin k → Side n) (u v w : Fin k → ℝ) : Prop where
  active : ∀ i, (S i).Nonempty
  y : ∀ i a, (((S i).filter fun e => e 1 = a).card:ℝ) ≤ u i*(S i).card
  x : ∀ i a, (((S i).filter fun e => e 0 = a).card:ℝ) ≤ v i*(S i).card
  z : ∀ i a, (((S i).filter fun e => e 2 = a).card:ℝ) ≤ v i*(S i).card
  pair : ∀ i a b, (((S i).filter fun e => e 0 = a ∧ e 2 = b).card:ℝ) ≤ w i*(S i).card

def bill (S : Fin k → Side n) (u v w : Fin k → ℝ) (i : Fin k) :=
  u i + 2*(n:ℝ)^(k-1)*n/(S i).card*(∏ j ∈ univ.erase i, v j) +
    (n:ℝ)^(2*(k-1))/(S i).card*(∏ j ∈ univ.erase i, w j)

def rate (S : Fin k → Side n) (u v w : Fin k → ℝ) :=
  4^k * ∑ i, bill S u v w i

def rotate (σ : Move n) (a : Fin 3 → Fin n) := (σ.1 (a 0),σ.2 (a 2))

def wins {S : Fin k → Side n} (x : Tuple S) (ω : Alignment n k) :=
  ∀ i j, rotate (ω i) (x i).val = rotate (ω j) (x j).val

def winners (S : Fin k → Side n) (ω : Alignment n k) :=
  univ.filter (fun x : Tuple S => wins x ω)

def degree {S : Fin k → Side n} (I : Finset (Tuple S)) (i : Fin k) (a : Fin n) : ℝ :=
  (I.filter fun x => (x i).val 1 = a).card

def collisions {S : Fin k → Side n} (I : Finset (Tuple S)) (i : Fin k) :=
  ∑ a, degree I i a ^ 2

end
end Ulam.Low
