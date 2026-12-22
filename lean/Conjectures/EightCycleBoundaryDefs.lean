import Conjectures.EightCycleQuadClosed

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {x y z : A} {b c : B} {t D K E F : ℕ} {U : Finset A} {V Y : Finset B}

def active (R : A → B → Prop) := univ.filter fun x => ∃ b, R x b

def Degrees (R : A → B → Prop) (t D : ℕ) := ∀ x, (links R x).card ≤ D*t^64

def Sparse (R : A → B → Prop) (t : ℕ) :=
  ∀ (U : Finset A) (V : Finset B), V.card ≤ t^68 →
    ((U ×ˢ V).filter fun p => R p.1 p.2).card ≤ 64*(U.card+V.card)

def middle (R : A → B → Prop) (x y z : A) :=
  z ≠ x ∧ z ≠ y ∧ ∃ b c, b ≠ c ∧ R x b ∧ R z b ∧ R z c ∧ R y c

def Middles (R : A → B → Prop) (t K : ℕ) :=
  ∀ x y, x ≠ y → (univ.filter (middle R x y)).card ≤ K*t^64

def hit (R : A → B → Prop) (V Y : Finset B) (x : A) :=
  ∃ b ∈ Y, ∃ c ∈ V, b ≠ c ∧ R x b ∧ R x c

def Hits (R : A → B → Prop) (t E F : ℕ) :=
  ∀ (V Y : Finset B), V.card ≤ E*t^64 → Y.card ≤ t^60 →
    (univ.filter (hit R V Y)).card ≤ F*t^64

@[simp] theorem active_iff : x ∈ active S ↔ ∃ b, S x b := by simp [active]

end
end EightCycle.Boundary
