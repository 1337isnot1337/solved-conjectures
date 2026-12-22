import Conjectures.EightCycleSplit

namespace EightCycle.Net
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
open Base Shifts Copies
variable {Z I O : Type*} {N A Q : ℕ}
variable [Field F] [AddCommGroup M] [Module F M] [Fintype M]
  (P : Net C Z F M I O K D R) {z r₀ : Z} {i j h h' : C} {x y w : M × M} {u v : I}
  {a a' d d' e e' s s' : Node Z M O} {c : K} {H : SimpleGraph (Node Z M O)}
variable {P} [Fintype I] [Fintype O] [Fintype C] [Fintype F] [Fintype Z]

structure Valid (P : Net C Z F M I O K D R) (N A Q b n : ℕ) : Prop where
  design : Design I O N A Q b P.rel
  free : rectangle_free n P.paint
  positive : 0 < n
  fieldSize : (Fintype.card C)^2 ≤ Fintype.card F

theorem inner_bound (hv : P.Valid N A Q b n) (hle : H ≤ P.graph c) (ho : Ordinary H) (z : Z) :
    #(innerEdges H z) ≤ Fintype.card C * cap R n D A := by
  rw [← card_univ]
  refine pieces univ (P.over H z) ?_ ?_
  · intro p hp
    obtain ⟨ha,hr⟩ := mem_inner.mp hp
    obtain ⟨j,hj⟩ := projections hle ha
    rw [hr] at hj
    exact ⟨j,mem_univ _,ha,hr,hj.symm⟩
  · exact fun _ _ _ _ he => base_bound hle ho hv.design hv.free hv.positive hv.fieldSize he

theorem scarce (hv : P.Valid N A Q b n) (hle : H ≤ P.graph c) (ho : Ordinary H)
    (hc : P.B.Center Node.root H z) (hm : ¬many (P.turns H z) R) :
    #(P.outerEdges H z) ≤ 2 * (R+1) * Fintype.card C * cap R n D A := by
  have ht : ∀ e ∈ P.turns H z, e.1 ≠ e.2 := by
    rintro ⟨i,j⟩ he
    obtain ⟨a,ha⟩ := mem_turns.mp he
    exact ha.2.1
  refine le_trans ?_ (Nat.mul_le_mul_right _ (few_turns ht hm))
  refine pieces (P.turns H z) (fun e =>
    P.over H (P.B.step e.2 (P.B.step e.1 z)) e.2) ?_ ?_
  · intro p hp
    obtain ⟨had,i,h,ha⟩ := mem_outer.mp hp
    refine ⟨(i,h),mem_turns.mpr ⟨_,ha⟩,had,ha.2.2,?_⟩
    have hr := ((projections hle).parent hc ha.2 had).2
    exact hr.trans (P.B.turn h _).symm
  · exact fun _ _ _ _ he => base_bound hle ho hv.design hv.free hv.positive hv.fieldSize he

end
end EightCycle.Net
