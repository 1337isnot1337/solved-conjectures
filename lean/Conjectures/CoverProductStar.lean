import Conjectures.CoverProductMinimum

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def star (V : Finset α) (r : ℕ) (x : α) :=
  (V.powersetCard r).filter (x ∈ ·)

theorem star_mem : e ∈ star V r x ↔ e ⊆ V ∧ e.card = r ∧ x ∈ e := by
  simp [star, and_assoc]

theorem star_extend (hx : x ∈ V) (hv : r ≤ V.card)
    (hs : D ⊆ V) (hd : D.card < r) : ∃ e ∈ star V r x, D ⊆ e := by
  obtain ⟨e,he,hu,hc⟩ := exists_subsuperset_card_eq (insert_subset hx hs)
    ((card_insert_le x D).trans hd) hv
  exact ⟨e,star_mem.mpr ⟨hu,hc,he (mem_insert_self _ _)⟩,fun _ hy => he (mem_insert_of_mem hy)⟩

theorem star_system (hx : x ∈ V) (hv : r ≤ V.card) (hr : 1 < r) : System V (star V r x) r := by
  refine ⟨fun _ h => (star_mem.mp h).1,fun _ h => (star_mem.mp h).2.1,fun y hy => ?_⟩
  obtain ⟨e,he,hs⟩ := star_extend hx hv (singleton_subset_iff.mpr hy) (by simpa using hr)
  exact ⟨e,he,singleton_subset_iff.mp hs⟩

theorem star_cover (hx : x ∈ V) (hv : r ≤ V.card) (hr : 1 < r) :
    Covers V (star V r x) (minimum V.card r) := by
  have hl : (V.erase x).card ≤ minimum V.card r * (r-1) := by
    rw [card_erase_of_mem hx,minimum]
    exact enough _ (by omega)
  have hc : Covers (V.erase x) (star V r x) (minimum V.card r) := by
    apply capacity (erase_subset x V) _ hl
    intro D hd ht
    obtain ⟨e,he,hs⟩ := star_extend hx hv hd (by omega)
    exact single he hs
  obtain ⟨M,hm,ht,hu⟩ := hc
  have hp := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (V.erase x).card)
  obtain ⟨e,he,_⟩ := mem_all.mp (hu hy)
  have h : x ∈ unionOf M := under he (star_mem.mp (hm he)).2.2
  exact ⟨M,hm,ht,by rw [← insert_erase hx];exact insert_subset h hu⟩

theorem attain_minimum (hv : r ≤ V.card) (hr : 3 ≤ r) :
    ∃ E, Parameters V E r 1 (minimum V.card r) := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < V.card)
  have g := star_system hx hv (by omega)
  have hc : Common V (star V r x) := ⟨x,hx,fun _ h => (star_mem.mp h).2.2⟩
  refine ⟨_,g,⟨⟨{x},singleton_subset_iff.mpr hx,fun _ h =>
    ⟨x,(star_mem.mp h).2.2,mem_singleton_self _⟩,card_singleton _⟩,?_⟩,
    star_cover hx hv (by omega),fun _ => g.common_lower hc (by omega)⟩
  intro T _ hh
  obtain ⟨e,he,_⟩ := g.through hx
  obtain ⟨y,_,hy⟩ := hh he
  exact card_pos.mpr ⟨y,hy⟩

end
end CoverProduct
