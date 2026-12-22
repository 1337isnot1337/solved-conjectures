import Conjectures.YanPengBalanceDefs

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V] {q : ℕ} {U : Finset V} {c : V → Fin q}
  {x : V} {G : Graph V}

theorem Balanced.erase_max (hc : Balanced c U) (hn : U.Nonempty) :
    ∃ x ∈ U, Balanced c (U.erase x) := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image U (fun y => (part c U (c y)).card) hn
  have hb (i : Fin q) : (part c U i).card ≤ (part c U (c x)).card := by
    by_cases h : (part c U i).Nonempty
    · obtain ⟨y,hy⟩ := h
      obtain ⟨hm,eq⟩ := mem_filter.mp hy
      exact eq ▸ hmax y hm
    · simp [not_nonempty_iff_eq_empty.mp h]
  have he (i : Fin q) : (part c (U.erase x) i).card =
      (part c U i).card - if c x = i then 1 else 0 := by
    have h : part c (U.erase x) i = (part c U i).erase x := by
      ext y
      simp only [part,mem_erase,mem_filter,and_assoc]
    rw [h,card_erase_eq_ite]
    simp [part,hx]
    split_ifs <;> omega
  refine ⟨x,hx,fun i j => ?_⟩
  rw [he,he]
  by_cases h : c x = j
  · subst j
    have := hb i
    split_ifs <;> omega
  · have := hc i j
    split_ifs <;> omega

theorem restrict_erase_count (hon : On G U) (x : V) :
    G.card = (restrict G (U.erase x)).card + degree G x := by
  have eq : restrict G (U.erase x) = G.filter (fun e => x ∉ e) := by
    apply filter_congr
    intro e he
    exact ⟨fun h hx => notMem_erase _ _ (h hx),fun hx y hy =>
      mem_erase.mpr ⟨fun h => hx (h ▸ hy),hon e he hy⟩⟩
  rw [eq,degree,star,add_comm]
  exact (card_filter_add_card_filter_not (s := G) (fun e => x ∈ e)).symm

theorem completeParts_erase_count (r : ℕ) (c : V → Fin q) (U : Finset V) (x : V) :
    (completeParts r c U).card = (completeParts r c (U.erase x)).card +
      degree (completeParts r c U) x := by
  have eq : restrict (completeParts r c U) (U.erase x) = completeParts r c (U.erase x) := by
    ext e
    simp only [restrict,mem_filter,mem_completeParts]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨a.1.trans (erase_subset _ _),a.2⟩,a.1⟩⟩
  rw [restrict_erase_count (completeParts_on r c U) x,eq]

end YanPengSparsePerfection.Turan
