import SuffixLoss
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Entropy of coordinate projections of a uniform finite relation -/

namespace Stars
open Finset

variable {V A : Type*} {S T : Finset V} {x y z : V → A}

/-- The two tuples coincide on every coordinate in S. -/
def Agree (S : Finset V) (x y : V → A) : Prop := ∀ i ∈ S, x i = y i

theorem Agree.refl (S : Finset V) (x : V → A) : Agree S x x := fun _ _ => rfl

theorem Agree.symm (h : Agree S x y) : Agree S y x := fun i hi => (h i hi).symm

theorem Agree.trans (h : Agree S x y) (k : Agree S y z) : Agree S x z :=
  fun i hi => (h i hi).trans (k i hi)

theorem Agree.mono (sub : S ⊆ T) (h : Agree T x y) : Agree S x y :=
  fun i hi => h i (sub hi)

variable [DecidableEq A] {R : Finset (V → A)}

instance (S : Finset V) (x y : V → A) : Decidable (Agree S x y) := by
  unfold Agree
  infer_instance

/-- Tuples in the relation with the same projection to S as x. -/
def fiber (R : Finset (V → A)) (S : Finset V) (x : V → A) : Finset (V → A) :=
  R.filter (Agree S x)

theorem mem_fiber : y ∈ fiber R S x ↔ y ∈ R ∧ Agree S x y := mem_filter

theorem fiber_eq (R : Finset (V → A)) (h : Agree S x y) :
    fiber R S x = fiber R S y := by
  ext z
  rw [mem_fiber, mem_fiber]
  exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩

/-- Number of tuples in a fiber, as a real number. -/
noncomputable def mass (R : Finset (V → A)) (S : Finset V) (x : V → A) : ℝ :=
  (fiber R S x).card

theorem mass_eq (R : Finset (V → A)) (h : Agree S x y) : mass R S x = mass R S y := by
  rw [mass, mass, fiber_eq R h]

theorem mass_pos (R : Finset (V → A)) (S : Finset V) (hx : x ∈ R) : 0 < mass R S x :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_fiber.mpr ⟨hx, Agree.refl _ _⟩⟩)

/-- For the uniform distribution on R the probability of the projection of
x is mass R S x divided by |R|. Average the negative log probability. -/
noncomputable def entropy (R : Finset (V → A)) (S : Finset V) : ℝ :=
  Real.log R.card - (∑ x ∈ R, Real.log (mass R S x)) / R.card

theorem entropy_empty (R : Finset (V → A)) (ne : R.Nonempty) : entropy R ∅ = 0 := by
  have same (x : V → A) : mass R ∅ x = R.card := by
    have eq : fiber R ∅ x = R := by ext y; simp [mem_fiber, Agree]
    rw [mass, eq]
  have pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  simp only [entropy, same, sum_const, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ pos.ne', sub_self]

end Stars
