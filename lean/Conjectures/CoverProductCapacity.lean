import Conjectures.CoverProductCovers
import Mathlib.Algebra.Order.Floor.Div

namespace CoverProduct
open Finset
noncomputable section

variable {α : Type*} [DecidableEq α]
  {V U W A B C D F G H I J K L P R S T X Y Z e f g : Finset α}
  {E M N : Finset (Finset α)} {x y z a b c : α}
  {r n k q d h i j l m t s : ℕ}
theorem ceiling (hr : 0 < r) : n ⌈/⌉ r ≤ t ↔ n ≤ t*r := by
  rw [ceilDiv_le_iff_le_mul hr,mul_comm]

theorem enough (n : ℕ) (hr : 0 < r) : n ≤ n ⌈/⌉ r * r := (ceiling hr).mp le_rfl

theorem single (he : e ∈ E) (hx : X ⊆ e) : Covers X E 1 :=
  ⟨{e},singleton_subset_iff.mpr he,by simp,hx.trans (under (mem_singleton_self _))⟩

theorem capacity (hu : U ⊆ V)
    (hz : ∀ D ⊆ V, D.card ≤ r → Covers D E 1) (h : U.card ≤ t*r) : Covers U E t := by
  induction t generalizing U with
  | zero =>
    have hx : U = ∅ := card_eq_zero.mp (by simpa using h)
    exact hx.symm ▸ empty_cover E
  | succ t ih =>
    rw [Nat.succ_mul] at h
    by_cases hl : U.card ≤ r
    · exact (hz _ hu hl).weaken (Subset.refl _) (by omega)
    obtain ⟨D,hd,hc⟩ := exists_subset_card_eq (show r ≤ U.card by omega)
    have ht := card_sdiff_add_card_eq_card hd
    have hw := ih (sdiff_subset.trans hu : U \ D ⊆ V) (by omega)
    exact (hw.add (hz _ (hd.trans hu) hc.le)).weaken (by grind) le_rfl

theorem full_cover (hv : r ≤ V.card) (h : V.powersetCard r ⊆ E) (hu : U ⊆ V)
    (ht : U.card ≤ t*r) : Covers U E t := by
  apply capacity hu _ ht
  intro D hd hc
  obtain ⟨e,he,hv,hr⟩ := exists_subsuperset_card_eq hd hc hv
  exact single (h (mem_powersetCard.mpr ⟨hv,hr⟩)) he

theorem System.ceil_le (g : System V E r) (hr : 0 < r) (hc : Covers V E t) :
    V.card ⌈/⌉ r ≤ t := (ceiling hr).mpr (g.edge_bound hc)

omit [DecidableEq α] in
theorem System.complete (g : System V E r) (hd : Dense V E r) : E = V.powersetCard r := by
  ext e
  rw [mem_powersetCard]
  refine ⟨fun he => ⟨g.inside he,g.uniform he⟩,fun ⟨he,hc⟩ => ?_⟩
  obtain ⟨f,hf,hs⟩ := hd _ he hc.ge
  rwa [← eq_of_subset_of_card_le hs (by rw [hc,g.uniform hf])]

theorem System.complete_number (g : System V E r) (hd : Dense V E r)
    (hr : 0 < r) (hv : r ≤ V.card) : EdgeNumber V E (V.card ⌈/⌉ r) :=
  ⟨full_cover hv (g.complete hd).symm.subset (Subset.refl _) (enough _ hr),
   fun _ => g.ceil_le hr⟩

end
end CoverProduct
