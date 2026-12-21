import Conjectures.CoverProductHub

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem quotient (hk : k+r = q*r+d+1) (hd : d < r) : k ⌈/⌉ r = q := by
  have hr : 0 < r := by omega
  apply le_antisymm ((ceiling hr).mpr (by omega))
  by_contra! hl
  have hn := Nat.mul_le_mul_right r (show k ⌈/⌉ r + 1 ≤ q from hl)
  rw [Nat.succ_mul] at hn
  have hc := enough k hr
  omega

theorem Hub.lower (g : Hub V U K r) (hc : Covers V (construction V U K r) t) :
    (U \ K).card ⌈/⌉ r + (V \ U).card ≤ t := by
  obtain ⟨M,hm,ht,hc⟩ := hc
  have hs := g.forced hm hc
  have hh : Covers (U \ K) (construction V U K r) (M \ spokes V U K).card := by
    refine ⟨M \ spokes V U K,sdiff_subset.trans hm,le_rfl,fun x hx => ?_⟩
    obtain ⟨hu,hk⟩ := mem_sdiff.mp hx
    obtain ⟨e,he,hy⟩ := mem_all.mp (hc (g.core hu))
    refine mem_all.mpr ⟨e,mem_sdiff.mpr ⟨he,?_⟩,hy⟩
    intro ho
    obtain ⟨y,hout,rfl⟩ := mem_image.mp ho
    have h : x = y := (mem_insert.mp hy).resolve_right hk
    exact (mem_sdiff.mp hout).2 (h ▸ hu)
  have hl := g.system.edge_bound hh
  have hr := g.large
  have hn := (ceiling (by omega : 0 < r)).mpr hl
  have hi := card_sdiff_add_card_eq_card hs
  rw [g.spokes_card] at hi
  omega

theorem Hub.upper (g : Hub V U K r) (hp : U.card < V.card) :
    Covers V (construction V U K r) ((U \ K).card ⌈/⌉ r + (V \ U).card) := by
  have hr := g.large
  have ha : Covers (U \ K) (construction V U K r) ((U \ K).card ⌈/⌉ r) :=
    full_cover g.size subset_union_left sdiff_subset (enough _ (by omega))
  have hb : Covers (K ∪ (V \ U)) (construction V U K r) (V \ U).card := by
    refine ⟨spokes V U K,subset_union_right,g.spokes_card.le,fun x hx => ?_⟩
    have hh := card_sdiff_add_card_eq_card g.core
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0 < (V \ U).card)
    rcases mem_union.mp hx with h | h
    · exact mem_all.mpr ⟨insert y K,mem_image_of_mem _ hy,mem_insert_of_mem h⟩
    exact mem_all.mpr ⟨insert x K,mem_image_of_mem _ h,mem_insert_self _ _⟩
  exact (ha.add hb).weaken (by grind) le_rfl

theorem attain_ordinary (hr : 3 ≤ r) (hn : V.card = q*r+d+h)
    (hk : k+r = q*r+d+1) (hq : 1 ≤ q) (hd : d < r) (hh : 1 ≤ h) :
    ∃ E, Parameters V E r k (q+h) := by
  have hl : r ≤ q*r := by simpa using Nat.mul_le_mul_right r hq
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq (show q*r+d ≤ V.card by omega)
  obtain ⟨K,hs,ht⟩ := exists_subset_card_eq (show r-1 ≤ U.card by omega)
  have g : Hub V U K r := ⟨by omega,by omega,hu,hs,by omega⟩
  have hi := card_sdiff_add_card_eq_card hu
  have hj := card_sdiff_add_card_eq_card hs
  have hx : (U \ K).card ⌈/⌉ r + (V \ U).card = q+h := by
    rw [show (U \ K).card = k by omega,quotient hk hd]
    omega
  refine ⟨_,g.system,g.transversal (by omega),?_⟩
  rw [← hx]
  exact ⟨g.upper (by omega),fun _ => g.lower⟩

end
end CoverProduct
