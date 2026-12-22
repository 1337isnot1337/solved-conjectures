import Conjectures.OddEquationSlot

/-! Centers for a finite collection of equations. At these centers,
a knot can vanish only if it vanishes on the entire product of the faces. -/
namespace OddEquation
open Finset
noncomputable section
variable {B : Type} (E : B → Law)
abbrev Center := Σ b, (E b).Label
abbrev Choice (e : Law) := e.I → Slot (Center E)

def faces (z : Center E → ℝ) : Prop :=
  RationalVec z ∧ ∀ b, ∑ j, (E b).normal j*z ⟨b,j⟩ = -((E b).a (E b).pivot:ℝ)

def inside (z : Center E → ℝ) : Prop := ∀ j, 0 < z j ∧ z j < 1

def regular (z : Center E → ℝ) : Prop :=
  faces E z ∧ inside E z ∧ ∀ b (s : Choice E (E b)), score (E b).a s z = 0 →
    ∀ y, faces E y → score (E b).a s y = 0

theorem faces_blend {x y : Center E → ℝ} {t : ℝ}
    (hx : faces E x) (hy : faces E y) (ht : Q t) : faces E (blend x y t) := by
  refine ⟨rational_blend hx.1 hy.1 ht,fun b => ?_⟩
  calc
    _ = (∑ j, (E b).normal j * x ⟨b,j⟩) +
        t*((∑ j, (E b).normal j * y ⟨b,j⟩) - ∑ j, (E b).normal j * x ⟨b,j⟩) := by
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by unfold blend;ring
    _ = _ := by rw [hx.2,hy.2];ring

variable [Fintype B]

theorem regular_exists : ∃ z, regular E z := by
  classical
  let D := fun p : Σ b, Choice E (E b) => score (E p.1).a p.2
  have h0 : ∃ z, faces E z ∧ inside E z := by
    exact ⟨fun p => (E p.1).origin p.2,⟨fun p => (E p.1).origin_Q p.2,fun b =>
      (E b).origin_form⟩,fun p => (E p.1).origin_in p.2⟩
  have hg : ∀ x y, inside E x → Near (inside E ∘ blend x y) := by
    intro x y hx
    exact Near.all (F:=fun i t => 0 < x i+t*(y i-x i) ∧ x i+t*(y i-x i) < 1)
      fun i => Near.interior (hx i).1 (hx i).2 _
  obtain ⟨z,hz,hi,h⟩ := avoid (faces E) (inside E) D
    (fun _ _ _ => faces_blend E) hg (fun _ => score_blend _ _) h0
  exact ⟨z,hz,hi,fun b s => h ⟨b,s⟩⟩

end
end OddEquation
