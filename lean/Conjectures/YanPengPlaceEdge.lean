import Conjectures.YanPengPlaceFixed

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place
variable {A : Box V a b m} {i j : Fin t} {T : Finset (Fin t)}

namespace Ready
variable {δ : ℝ} [Nonempty (Draw (slots a b) m)] (h : Ready r n G W e c x y A δ)

include h in
theorem ordinary_edge (ht : T.card = r) (ha : a ∉ T) :
    freq (fun ω => T.image (place A x y ω) ∉ G) ≤ δ * rate r := by
  have hr := h.rank
  by_cases hb : b ∈ T
  · have sub : T.erase b ⊆ slots a b := by
      intro i hi
      obtain ⟨hne,hin⟩ := mem_erase.mp hi
      exact mem_slots.mpr ⟨fun eq => ha (eq ▸ hin),hne⟩
    have card : (T.erase b).card = r-1 := by rw [card_erase_of_mem hb,ht]
    refine h.bound sub (by omega) (M := star (absent r c W G) y)
      (fun s hs => (absent_size (mem_star.mp hs).1).le) ?_ ?_
    · rw [card]; exact h.holes _ h.ordinary
    · intro ω miss
      refine ⟨_,mem_star.mpr ⟨h.missing_cross ω ht (fun q => (ha q).elim)
        (fun q => (ha q).elim) miss,?_⟩,image_subset_image (erase_subset _ _)⟩
      simpa only [place_b h.ne] using mem_image_of_mem (place A x y ω) hb
  · have sub : T ⊆ slots a b := by
      intro i hi
      exact mem_slots.mpr ⟨fun eq => ha (eq ▸ hi),fun eq => hb (eq ▸ hi)⟩
    refine h.bound sub ht.le (M := absent r c W G) (fun s hs => (absent_size hs).le) ?_ ?_
    · rw [ht]; exact absent_card (by omega) h.holes
    · intro ω miss
      exact ⟨_,h.missing_cross ω ht (fun q => (ha q).elim)
        (fun q => (ha q).elim) miss,Subset.rfl⟩

include h in
theorem special_edge (ht : T.card = r) (ha : a ∈ T) (hb : b ∉ T) :
    freq (fun ω => T.image (place A x y ω) ∉ G) ≤ gap r q * rate r := by
  have sub : T.erase a ⊆ slots a b := by
    intro i hi
    obtain ⟨hne,hin⟩ := mem_erase.mp hi
    exact mem_slots.mpr ⟨hne,fun eq => hb (eq ▸ hin)⟩
  have card : (T.erase a).card = r-1 := by rw [card_erase_of_mem ha,ht]
  rcases h.special with hax|link
  · refine h.bound sub (by omega) (M := star (absent r c W G) x)
      (fun s hs => (absent_size (mem_star.mp hs).1).le) ?_ ?_
    · rw [card]
      exact (h.holes x hax.1).trans (mul_le_mul_of_nonneg_right h.small (by positivity))
    · intro ω miss
      refine ⟨_,mem_star.mpr ⟨h.missing_cross ω ht (fun _ => hb)
        (fun _ => hax) miss,?_⟩,image_subset_image (erase_subset _ _)⟩
      simpa only [place_a] using mem_image_of_mem (place A x y ω) ha
  · refine h.bound sub (by omega) (M := missedLink r W G x) ?_ ?_ ?_
    · intro s hs
      rw [(mem_powersetCard.mp (mem_filter.mp hs).1).2]
      omega
    · rw [card]; exact link
    · intro ω miss
      exact ⟨_,h.slot_a ω ht ha miss,Subset.rfl⟩

end Ready
end Place

end
end YanPengSparsePerfection.Turan
