import Conjectures.UlamMomentPattern
import Conjectures.UlamEmbedUniform
import Mathlib.Data.Fintype.Perm

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n K r : ℕ}

abbrev Link (n : ℕ) := Finset (Fin n × Fin n)
abbrev Sample (n r : ℕ) := Fin r → Fin n × Fin n
abbrev Move (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
abbrev Alignment (n K : ℕ) := Fin K → Move n

def rows (R : Fin n → Link n) := univ.filter fun u => (R u).Nonempty

def Ordered (a : Sample n r) :=
  Injective (fun j => (a j).1) ∧ Injective (fun j => (a j).2)

def Witness (A : Link n) (R : Fin K → Fin n → Link n)
    (r : ℕ) (ω : Alignment n K) (v : Fin K → Fin n) : Prop :=
  ∃ a : Sample n r, (∀ j, a j ∈ A) ∧ Ordered a ∧
    ∀ i j, ((ω i).1 (a j).1, (ω i).2 (a j).2) ∈ R i (v i)

def pushed (σ : Move n) (a : Sample n r) : Sample n r :=
  fun j => (σ.1 (a j).1,σ.2 (a j).2)

def cell (M : Link n) (e : Fin n × Fin n) : ℝ :=
  if e ∈ M then (M.card:ℝ)⁻¹ else 0

def draw (M : Link n) (a : Sample n r) := ∏ j, cell M (a j)

def factor (M : Link n) (a : Sample n r) (σ : Move n) :=
  (n:ℝ)^(2*r)*draw M (pushed σ a)

def live (A : Link n) (a : Sample n r) := if Ordered a then draw A a else 0

def pick (R : Fin n → Link n) (a : Sample n r) (σ : Move n) (x : Fin n) :=
  if x ∈ rows R then ((rows R).card:ℝ)⁻¹*factor (R x) a σ else 0

def localFactor (R : Fin K → Fin n → Link n) (ω : Alignment n K) (a : Sample n r)
    (i : Fin K) (x : Fin n) := pick (R i) a (ω i) x

end
end Ulam.Moment
