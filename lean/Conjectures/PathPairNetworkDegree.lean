import Conjectures.PathPairLayout

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I W : Type} [Fintype W] {b d n Q m : ℕ} {N : ℕ → W → W}

private def nearby (v : Rack n N b) (j : ℕ) : Finset (Rack n N b) :=
  ((univ.filter fun w => N (level v) w = nameAt v) ×ˢ (univ : Finset (Fin b))).image
    fun p => emit n N j p.1 p.2

private theorem nearby_card (cap : ∀ j ≤ n, Cap (N j) Q) (v : Rack n N b) (j : ℕ) :
    (nearby v j).card ≤ Q*b := by
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fin]
  have hv : level v ≤ n := by
    obtain ⟨t,h,u⟩ := mem_biUnion.mp v.1.property
    obtain ⟨_,_,e⟩ := mem_image.mp u
    have a : t = level v := congrArg Prod.fst e
    rw [← a]
    exact Nat.le_of_lt_succ (mem_range.mp h)
  exact Nat.mul_le_mul_right _ (cap _ hv _)

private theorem Forward.close {v w : Rack n N b} (h : Forward v w) :
    w ∈ nearby v (level v + 1) ∧ v ∈ nearby w (level w - 1) := by
  obtain ⟨j,hj,x,a,c,rfl,rfl⟩ := h
  rw [emit_level _ _ hj,emit_level _ _ hj.le,Nat.succ_sub_one]
  constructor
  · refine mem_image.mpr ⟨(x,c),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩,rfl⟩
    rw [emit_level _ _ hj.le, emit_name _ _ hj.le]
  · refine mem_image.mpr ⟨(x,a),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_univ _⟩,rfl⟩
    rw [emit_level _ _ hj, emit_name _ _ hj]

theorem network_degree (cap : ∀ j ≤ n, Cap (N j) Q) (b : ℕ) :
    (network n N b).maxDegree ≤ 2*b*Q := by
  apply maxDegree_le_of_forall_degree_le
  intro v
  have sub : (network n N b).neighborFinset v ⊆
      nearby v (level v+1) ∪ nearby v (level v-1) := by
    intro w hw
    rw [mem_neighborFinset] at hw
    exact mem_union.mpr (Or.imp (fun h => Forward.close h |>.1)
      (fun h => Forward.close h |>.2) hw)
  rw [← card_neighborFinset_eq_degree]
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add (nearby_card cap _ _) (nearby_card cap _ _)).trans ?_))
  rw [Nat.mul_comm (2*b),Nat.mul_left_comm,two_mul]
end
end PathPair
