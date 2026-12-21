import Conjectures.CoverProductIsolates

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem Cut.far (u : Cut V E r q d h A j R P M m 1)
    (hx : x ∈ P) (hy : Loose R M m y) : ¬ Adj E x y := by
  have hr := u.core
  have hp := u.isolated
  rw [hp] at hx
  obtain ⟨hy,hc⟩ := hy
  have hj := u.quotient
  have hs := u.matching.1.add (hc.enlarge u.family)
  rw [← Nat.add_assoc,hj] at hs
  have hd : Disjoint A (R.erase y) := disjoint_left.mpr fun _ ha ht =>
    (mem_sdiff.mp (hr (mem_erase.mp ht).2)).2 ha
  have hn := u.rest.order
  have hv := union_subset u.sub ((erase_subset y R).trans (hr.trans sdiff_subset))
  have ht := card_erase_add_one hy
  have hy' := hr hy
  exact u.orig.independent hs hv
    (by rw [card_union_of_disjoint hd,u.matching.2,← hj,Nat.add_mul];omega)
    (by grind) (by grind) (by grind)

theorem Bad.wide (g : Bad V E r q d h) : r ≤ V.card := by
  have := g.order
  have hl : r ≤ q*r := by simpa using Nat.mul_le_mul_right r g.pos
  omega

theorem Bad.full (g : Bad V E r q d 0) : V.powersetCard r ⊆ E :=
  (g.sys.complete (by simpa using g.dense)).symm.subset

theorem Bad.pair (g : Bad V E r q d 0) (hx : x ∈ V) (hy : y ∈ V) : Adj E x y := by
  have hl := g.large
  have ht := card_insert_le x ({y} : Finset α)
  rw [card_singleton] at ht
  obtain ⟨e,he,hu,hc⟩ := exists_subsuperset_card_eq
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by omega) g.wide
  exact ⟨e,g.full (mem_powersetCard.mpr ⟨hu,hc⟩),he (by simp),he (by simp)⟩

theorem Bad.miss_pair (g : Bad V E r q d i) (hi : i ≤ 1) (s : Apart V E a b) :
    i = 1 ∧ d+1 = r ∧ ∀ x ∈ rest V a b, Universal V E x := by
  have h : i = 1 := by
    by_contra h
    have h0 : i = 0 := by omega
    subst i
    exact s.separate (g.pair s.left s.right)
  subst i
  exact ⟨rfl,(s.reserved g).1,fun _ => s.universal g⟩

end
end CoverProduct
