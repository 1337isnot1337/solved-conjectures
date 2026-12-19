import Conjectures.CoverProductCapacity
import Conjectures.CoverProductDense

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
def minimum (n r : ℕ) := (n-1) ⌈/⌉ (r-1)

def Common (V : Finset α) (E : Finset (Finset α)) :=
  ∃ x ∈ V, ∀ ⦃e⦄, e ∈ E → x ∈ e

theorem System.common_iff (g : System V E r) (h : Transversal V E k)
    (hr : 0 < r) (hv : r ≤ V.card) : Common V E ↔ k = 1 := by
  constructor
  · rintro ⟨x,hx,hx'⟩
    have ht := h.2 {x} (singleton_subset_iff.mpr hx) fun _ he =>
      ⟨x,hx' he,mem_singleton_self _⟩
    have hl := (g.bounds h hv hr).1
    rw [card_singleton] at ht
    omega
  intro hk
  obtain ⟨T,hs,hu,hc⟩ := h.1
  obtain ⟨x,rfl⟩ := card_eq_one.mp (hc.trans hk)
  refine ⟨x,singleton_subset_iff.mp hs,fun e he => ?_⟩
  obtain ⟨y,hy,ht⟩ := hu he
  rwa [← mem_singleton.mp ht]

theorem System.common_lower (g : System V E r) (h : Common V E)
    (hr : 1 < r) (hc : Covers V E t) : minimum V.card r ≤ t := by
  obtain ⟨x,hx,hu⟩ := h
  obtain ⟨M,hm,ht,hc⟩ := hc
  rw [minimum,ceiling (by omega : 0 < r-1),← card_erase_of_mem hx]
  have hs : V.erase x ⊆ M.biUnion (fun e => e.erase x) := by
    intro y hy
    obtain ⟨h1,h2⟩ := mem_erase.mp hy
    obtain ⟨e,he,hg⟩ := mem_all.mp (hc h2)
    exact mem_biUnion.mpr ⟨e,he,mem_erase.mpr ⟨h1,hg⟩⟩
  refine (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ (r-1) ?_).trans
    (Nat.mul_le_mul_right _ ht))
  intro e he
  rw [card_erase_of_mem (hu (hm he)),g.uniform (hm he)]

theorem twice (hr : 3 ≤ r) (hv : r ≤ n) (hc : n ≤ t*r) : minimum n r < 2*t := by
  have ht : 1 ≤ t := Nat.pos_of_ne_zero fun h => by simp [h] at hc; omega
  have hm := Nat.mul_le_mul_right (r-2) ht
  rw [one_mul] at hm
  have hc' : n-1 ≤ (2*t-1)*(r-1) := by
    rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one,mul_assoc]
    rw [Nat.mul_sub] at hm
    have hp := Nat.mul_le_mul_left t (show 2 ≤ r by omega)
    omega
  have hl := (ceiling (by omega : 0 < r-1)).mpr hc'
  exact (show minimum n r ≤ 2*t-1 from hl).trans_lt (by omega)

theorem minimum_product (g : Parameters V E r k t) (hr : 3 ≤ r) (hv : r ≤ V.card) :
    minimum V.card r ≤ k*t ∧
    (k*t = minimum V.card r ↔ Common V E ∧ Covers V E (minimum V.card r)) := by
  have he := g.1.common_iff g.2.1 (by omega) hv
  by_cases h : k = 1
  · have hu := he.mpr h
    have hl := g.1.common_lower hu (by omega) g.2.2.1
    rw [h,one_mul]
    exact ⟨hl,⟨fun ht => ⟨hu,ht ▸ g.2.2.1⟩,fun h' => le_antisymm (g.2.2.2 _ h'.2) hl⟩⟩
  have hk := (g.1.bounds g.2.1 hv (by omega)).1
  have h' := (twice hr hv (g.1.edge_bound g.2.2.1)).trans_le
    (Nat.mul_le_mul_right t (show 2 ≤ k by omega))
  exact ⟨h'.le,iff_of_false h'.ne' fun hh => h (he.mp hh.1)⟩

end
end CoverProduct
