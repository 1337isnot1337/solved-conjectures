import Conjectures.CoverProductClique

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
omit [DecidableEq α] in
theorem Clique.adj (hc : Clique E r X) (hx : x ∈ X) (hy : y ∈ X) (hr : 2 ≤ r)
    (hs : r ≤ X.card) : Adj E x y := by
  classical
  have h := card_insert_le x ({y} : Finset α)
  rw [card_singleton] at h
  obtain ⟨e,he,ht,hf⟩ := exists_subsuperset_card_eq
    (insert_subset hx (singleton_subset_iff.mpr hy)) (h.trans hr) hs
  exact ⟨e,hc.edge ht hf,he (by simp),he (by simp)⟩

theorem Bad.some_edge (g : Bad V E r q d h) : ∃ A, A ∈ E := by
  have := g.wide
  have := g.large
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < V.card)
  obtain ⟨A,ha,_⟩ := g.sys.through hx
  exact ⟨A,ha⟩

theorem Bad.full_absurd (g : Bad V E r q d h) (hh : 2 ≤ h)
    (hf : AllFull V E r q d h m) : False := by
  obtain ⟨A,ha⟩ := g.some_edge
  obtain ⟨R,P,M,u⟩ := hf _ ha
  have hn := u.excess
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < P.card)
  obtain ⟨y,hy,hne⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset α).card < P.card by rw [card_singleton];omega)
  have hxy : x ≠ y := by grind
  have hl := g.large
  have hc := g.sys.uniform ha
  obtain ⟨a,hA⟩ := card_pos.mp (by omega : 0 < A.card)
  have ho := u.isolated
  have ht := u.core
  have hx' := u.part hx
  have hy' := u.part hy
  let B := insert x (A.erase a)
  have hB : B.card = r := by
    unfold B
    rw [card_insert_of_notMem (by grind),card_erase_add_one hA,hc]
  have hb := (u.replace hf ha hx).edge (show B ⊆ insert x A by unfold B;grind) hB
  obtain ⟨S,U,N,v⟩ := hf _ hb
  have hr : Disjoint R B := by
    rw [ho] at hx
    unfold B
    exact disjoint_left.mpr (by grind)
  have hs := v.keep u.clique u.rest.wide hr
  have he := eq_of_subset_of_card_le hs (by rw [u.rest.order,v.rest.order])
  have hUy : y ∈ U := by
    rw [v.isolated,← he]
    rw [ho] at hy
    unfold B
    grind
  have hF := v.replace hf hb hUy
  have hcard := card_le_card (subset_insert y B)
  exact u.leftover hx hy hxy (hF.adj (by simp [B]) (mem_insert_self _ _)
    (by omega) (by omega))

end
end CoverProduct
