import StarCliques

/-!
# Recovering the edges from two block sizes

A large block uses the full degree allowance at every (i+1)-set it covers.
For an edge outside the blocks, fix i of its vertices. All one-vertex
extensions within the edge must then use the unique small block on that
i-set, putting the whole edge in the block.
-/

namespace Stars
open Finset

theorem leftover_edges {A : Type*} [DecidableEq A] [Fintype A]
    {V : Finset A} {B H : Finset (Finset A)} {i t : ℕ}
    (sub : ∀ X ∈ B, X ⊆ V)
    (shapes : ∀ X ∈ B, X.card = i+1+t ∨ X.card = i+t)
    (cover : ∀ P : Finset A, P ⊆ V → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X)
    (small : ∀ P : Finset A, P ⊆ V → P.card = i → ∃! X, X ∈ B ∧ P ⊆ X ∧ X.card = i+t)
    (u : Uniform H (i+2)) (hs : ∀ F ∈ H, F ⊆ V)
    (degree : ∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t)
    (inside : B.biUnion (powersetCard (i+2)) ⊆ H) :
    H = B.biUnion (powersetCard (i+2)) := by
  refine Subset.antisymm ?_ inside
  intro F hf
  by_contra extra
  have size := u F hf
  -- A large block through Q already provides t distinct edges through Q.
  have short (Q : Finset A) (qf : Q ⊆ F) (hq : Q.card = i+1) :
      ∃ Y ∈ B, Q ⊆ Y ∧ Y.card = i+t := by
    obtain ⟨Y,hy,qy⟩ := (cover Q (qf.trans (hs F hf)) hq).exists
    refine ⟨Y,hy,qy,(shapes Y hy).resolve_left ?_⟩
    intro large
    have full : ((powersetCard (i+2) Y).filter (Q ⊆ ·)).card = t := by
      rw [card_filter_powersetCard_subset Q Y (i+2) qy (by omega), large, hq]
      simp
    have incl : (powersetCard (i+2) Y).filter (Q ⊆ ·) ⊆ H.filter (Q ⊆ ·) := by
      intro D hd
      obtain ⟨dy,qd⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨inside (mem_biUnion.mpr ⟨Y,hy,dy⟩),qd⟩
    have eq := eq_of_subset_of_card_le incl ((degree Q hq).trans_eq full.symm)
    have mem : F ∈ (powersetCard (i+2) Y).filter (Q ⊆ ·) := by
      rw [eq]
      exact mem_filter.mpr ⟨hf,qf⟩
    exact extra (mem_biUnion.mpr ⟨Y,hy,(mem_filter.mp mem).1⟩)
  -- The small block on P contains every other vertex of F.
  obtain ⟨P,pf,hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
  obtain ⟨X,hx,px,sx⟩ := (small P (pf.trans (hs F hf)) hp).exists
  refine extra (mem_biUnion.mpr ⟨X,hx,mem_powersetCard.mpr ⟨?_,size⟩⟩)
  intro y yf
  by_cases yp : y ∈ P
  · exact px yp
  obtain ⟨Y,hy,qy,sy⟩ := short (insert y P) (insert_subset yf pf)
    (by rw [card_insert_of_notMem yp, hp])
  have eq : Y = X := (small P (px.trans (sub X hx)) hp).unique
    ⟨hy,(subset_insert _ _).trans qy,sy⟩ ⟨hx,px,sx⟩
  exact eq ▸ qy (mem_insert_self _ _)

end Stars
