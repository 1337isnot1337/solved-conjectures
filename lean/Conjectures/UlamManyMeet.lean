import Conjectures.UlamManyDefs
import Conjectures.UlamLinkPiece

/-! Index a small vertex set, padding the index to a common size. Each row is a link avoiding every index in the original small set. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}
open Duo
variable {V : Type} [DecidableEq V] {Q R : System V} {T U e : Finset V}
  {h : ℕ} {f g : Fin h ↪ V} {i : Fin h} {v : V}


omit [DecidableEq V] in
theorem pad (T : Finset V) [Fintype V] (small : T.card ≤ h) (large : h ≤ Fintype.card V) :
    ∃ f : Fin h ↪ V, ∀ v ∈ T, ∃ i, f i = v := by
  obtain ⟨U,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ T) small (by rwa [card_univ])
  let p := U.equivFinOfCardEq size
  let f : Fin h ↪ V := p.symm.toEmbedding.trans (Embedding.subtype _)
  refine ⟨f,?_⟩
  intro v hv
  refine ⟨p ⟨v,sub hv⟩,?_⟩
  exact congrArg Subtype.val (p.symm_apply_apply ⟨v,sub hv⟩)

def row (Q : System V) (T : Finset V) (v : V) :=
  (link Q v).filter (fun e => v ∈ T ∧ Disjoint e T)

theorem row_membership : e ∈ row Q T v ↔ insert v e ∈ Q ∧ v ∈ T ∧ Disjoint e T := by
  rw [row,mem_filter,mem_link]
  exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a =>
    ⟨⟨fun ve => disjoint_left.mp a.2.2 ve a.2.1,a.1⟩,a.2⟩⟩

theorem row_pairs (q : Triple Q) (T : Finset V) (v : V) : Duo.Pairs (row Q T v) :=
  fun _ he => q.pair (mem_filter.mp he).1

theorem rows_large (Q : System V) (hit : ∀ v ∈ T, ∃ i, f i = v) :
    (Q.filter (fun e => (e ∩ T).card = 1)).card ≤ ∑ i, (row Q T (f i)).card := by
  let L := fun i => (row Q T (f i)).image fun e => insert (f i) e
  have sub : (Q.filter (fun e => (e ∩ T).card = 1)) ⊆ univ.biUnion L := by
    intro e he
    obtain ⟨hq,c⟩ := mem_filter.mp he
    obtain ⟨v,eq⟩ := card_eq_one.mp c
    obtain ⟨ve,vt⟩ := mem_inter.mp (show v ∈ e ∩ T by rw [eq]; simp)
    obtain ⟨i,rfl⟩ := hit v vt
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨e.erase (f i),?_,insert_erase ve⟩⟩
    rw [row_membership,insert_erase ve]
    refine ⟨hq,vt,disjoint_left.mpr ?_⟩
    intro y hy yt
    have ymem := mem_inter.mpr ⟨(mem_erase.mp hy).2,yt⟩
    rw [eq] at ymem
    exact (mem_erase.mp hy).1 (mem_singleton.mp ymem)
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum (fun _ _ => card_image_le)))

end
end Ulam.Many
