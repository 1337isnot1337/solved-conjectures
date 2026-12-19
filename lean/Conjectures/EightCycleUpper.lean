import Conjectures.EightCycleScarce
import Conjectures.EightCycleNeighbors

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

theorem crowded (hv : P.Valid N A Q b n) (hb : 0 < b) (hle : H ≤ P.graph c)
    (ho : Ordinary H) (hc : P.B.Center Node.root H z) (hm : many (P.turns H z) R) :
    #(P.outerEdges H z) ≤ (N*Q + Fintype.card C*(N/b)) * (A * (Fintype.card C * N * A)) := by
  obtain ⟨w,hw⟩ := main_tag hle ho hc hm
  have hu : #(P.occurrences H z w) ≤ N*Q + Fintype.card C*(N/b) := by
    have ht := hv.design.thin _ (twice hle ho hc hm hw)
    have hq : #(P.both H z w) ≤ N/b := by
      rw [Nat.le_div_iff_mul_le hb,mul_comm]
      exact ht.le
    exact (P.occurrence_bound H z w).trans (Nat.add_le_add hv.design.indices.le
      (Nat.mul_le_mul_left _ hq))
  refine le_trans ?_ (Nat.mul_le_mul_right _ hu)
  refine pieces (P.occurrences H z w) (fun e p => p.2.root = P.B.step e.1 z ∧
    p.2.tag = P.advance z e.1 w e.2 ∧ P.rel e.2 p.2.copy) ?_ ?_
  · intro p hp
    obtain ⟨had,i,h,ha⟩ := mem_outer.mp hp
    obtain ⟨u,hu,hx,hr⟩ := record hle ho hc hm hw ha had
    exact ⟨(i,u),in_occurrences.mpr hu,(ha.level_of hle hc had).2,hx,hr⟩
  · intro e _ T ht he
    exact arm_cap hv.design hle (fun _ hp => (mem_outer.mp (ht hp)).1) he

def limit (f D R N A Q b n : ℕ) :=
  (f + 2*(R+1)*f) * cap R n D A + (N*Q + f*(N/b)) * (A*(f*N*A))

theorem upper [Nonempty Z] [DecidableRel H.Adj] (hv : P.Valid N A Q b n)
    (hb : 0 < b) (hle : H ≤ P.graph c) (ho : Ordinary H) :
    H.edgeFinset.card ≤ limit (Fintype.card C) D R N A Q b n := by
  obtain ⟨z,hc⟩ := (projections hle).center ho
  apply (split hle hc).trans
  unfold limit
  rw [add_mul,add_assoc]
  refine Nat.add_le_add (inner_bound hv hle ho z) ?_
  by_cases hm : many (P.turns H z) R
  · exact le_add_left (crowded hv hb hle ho hc hm)
  · exact le_add_right (scarce hv hle ho hc hm)

end
end EightCycle.Net
