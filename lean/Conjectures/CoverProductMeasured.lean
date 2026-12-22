import Conjectures.CoverProductMaximum
import Conjectures.CoverProductStar

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}

theorem System.measured (g : System V E r) (hr : 0 < r) :
    ∃ k t, Parameters V E r k t := by
  classical
  have hc : ∃ i, Covers V E i := ⟨V.card,hits_cost (fun _ hx => g.through hx)⟩
  have ht : ∃ k, ∃ T ⊆ V, Hits E T ∧ T.card = k := by
    refine ⟨V.card,V,Subset.rfl,?_,rfl⟩
    intro e he
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [g.uniform he];exact hr)
    exact ⟨x,hx,g.inside he hx⟩
  refine ⟨Nat.find ht,Nat.find hc,g,⟨Nat.find_spec ht,?_⟩,Nat.find_spec hc,?_⟩
  · intro T hu h
    exact Nat.find_min' ht ⟨T,hu,h,rfl⟩
  exact fun _ h => Nat.find_min' hc h

theorem positive_edge_number (g : System V E r) (hp : 0 < V.card) (hc : Covers V E t) :
    1 ≤ t := by
  have := g.edge_bound hc
  by_contra! h
  rw [show t = 0 by omega,zero_mul] at this
  omega

theorem allowance_pos (hr : 3 ≤ r) (hv : r ≤ V.card) (hk : k ∈ keys V.card r) :
    1 ≤ allowance V.card r k := by
  obtain ⟨_,g⟩ := listed hr hv hk
  exact positive_edge_number g.1 (by omega) g.2.2.1

theorem Parameters.unique (g : Parameters V E r k t) (h : Parameters V E r i j) :
    k = i ∧ t = j := by
  obtain ⟨T,ht,hT,he⟩ := g.2.1.1
  obtain ⟨U,hu,hU,hf⟩ := h.2.1.1
  have := g.2.1.2 U hu hU
  have := h.2.1.2 T ht hT
  exact ⟨by omega,(g.2.2.2 j h.2.2.1).antisymm (h.2.2.2 t g.2.2.1)⟩

end
end CoverProduct
