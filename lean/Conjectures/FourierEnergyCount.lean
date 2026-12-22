import Conjectures.FourierEnergyTerms

/-! The graph stores both orientations of each edge, so its cardinality
is E(a) minus two trivial representations for each other element. -/

namespace FourierDim.Energy
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G] [Module (ZMod 2) G]
variable {S : Finset G} {a : G}

theorem edges (ha : a ∈ S) :
    (R S a).card + 2*(S.card - 1) = E S a := by
  have maps : ∀ e ∈ R S a, e.1 ∈ S.erase a :=
    fun _ he => (mem_product.mp (mem_filter.mp he).1).1
  have total : (∑ x ∈ S.erase a, ((R S a).filter fun e => e.1 = x).card) = (R S a).card := by
    simpa using sum_fiberwise_of_maps_to maps (fun _ : G × G => (1:ℕ))
  have eq := sum_congr (s₁:=S.erase a) rfl (fun _ hx => star_card ha hx)
  rw [sum_add_distrib,total,sum_const,smul_eq_mul,card_erase_of_mem ha,mul_comm] at eq
  exact eq

theorem edge_cap (ha : a ∈ S) {M : ℝ} (pos : 0 ≤ M)
    (b : ∀ x ∈ S.erase a, (r S (a+x):ℝ) ≤ M) (x : G) :
    (((R S a).filter fun e => e.1 = x).card:ℝ) ≤ M := by
  by_cases hx : x ∈ S.erase a
  · exact le_trans (Nat.cast_le.mpr ((Nat.le_add_right _ 2).trans_eq (star_card ha hx))) (b x hx)
  have nil : ((R S a).filter fun e => e.1 = x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e h
    obtain ⟨m,eq⟩ := mem_filter.mp h
    exact hx (eq ▸ (mem_product.mp (mem_filter.mp m).1).1)
  rwa [nil,card_empty,Nat.cast_zero]

end
end FourierDim.Energy
