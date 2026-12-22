import Conjectures.CoverProductBoundary

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def remove (E : Finset (Finset α)) (A : Finset α) : Finset (Finset α) :=
  E.filter (fun e => e ∩ A = ∅)

theorem remove_mem : e ∈ remove E A ↔ e ∈ E ∧ Disjoint e A := by
  simp [remove,disjoint_iff_inter_eq_empty]

theorem system_of_uniform (h : ∀ e ∈ M, e.card = r) : System (unionOf M) M r :=
  ⟨fun _ he => under he,fun _ he => h _ he,fun _ hx => mem_all.mp hx⟩

theorem System.removed (g : System V E r) (A : Finset α) :
    System (unionOf (remove E A)) (remove E A) r :=
  system_of_uniform fun _ he => g.uniform (remove_mem.mp he).1

theorem System.residual (g : System V E r) (A : Finset α) :
    unionOf (remove E A) ⊆ V \ A := by
  intro x hx
  obtain ⟨e,he,hy⟩ := mem_all.mp hx
  obtain ⟨h,hd⟩ := remove_mem.mp he
  exact mem_sdiff.mpr ⟨g.inside h hy,disjoint_left.mp hd hy⟩

theorem inherited (hd : Dense V E n) (hs : X ⊆ V \ A) (hc : n ≤ X.card) :
    Contains (remove E A) X := by
  obtain ⟨e,he,h⟩ := hd _ (hs.trans sdiff_subset) hc
  exact ⟨e,remove_mem.mpr ⟨he,disjoint_left.mpr fun _ hx => (mem_sdiff.mp (hs (h hx))).2⟩,h⟩

theorem Bad.support_size (g : Bad V E r q d h) (hp : Packed E r j A)
    (hs : A ⊆ V) (hj : j < q) : r ≤ (unionOf (remove E A)).card := by
  have hn := g.order
  have hl := Nat.mul_le_mul_right r (show j+1 ≤ q from hj)
  rw [Nat.succ_mul] at hl
  have hc := card_sdiff_add_card_eq_card hs
  rw [hp.2] at hc
  obtain ⟨e,he,_⟩ := inherited g.dense (Subset.refl (V \ A)) (by omega)
  exact ((g.sys.removed A).uniform he).ge.trans (card_le_card (under he))

end
end CoverProduct
