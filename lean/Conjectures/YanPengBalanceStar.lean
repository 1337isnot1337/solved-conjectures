import Conjectures.YanPengBalanceCount

/-! The degree at a vertex counts transversals of r−1 other classes. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r q : ℕ} {U e : Finset V} {x : V} {c : V → Fin q}

theorem star_erase (h : e ∈ star (completeParts r c U) x) :
    e.erase x ∈ transversals c U ((e.erase x).image c) ∧
      (e.erase x).image c ∈ powersetCard (r-1) (univ.erase (c x)) := by
  obtain ⟨he,hx⟩ := mem_filter.mp h
  obtain ⟨hu,hr,hc⟩ := mem_completeParts.mp he
  have inj := hc.mono (show (↑(e.erase x) : Set V) ⊆ ↑e from erase_subset _ _)
  refine ⟨mem_transversals.mpr ⟨(erase_subset _ _).trans hu,inj,rfl⟩,
    mem_powersetCard.mpr ⟨?_,?_⟩⟩
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨ne,hye⟩ := mem_erase.mp hy
    exact mem_erase.mpr ⟨fun h => ne (hc hye hx h),mem_univ _⟩
  · rw [card_image_of_injOn inj,card_erase_of_mem hx,hr]

theorem completeParts_degree (hx : x ∈ U) (hr : 1 ≤ r) (c : V → Fin q) :
    degree (completeParts r c U) x =
      ∑ S ∈ powersetCard (r-1) (univ.erase (c x)), ∏ i ∈ S, (part c U i).card := by
  have maps : Set.MapsTo (fun e : Finset V => (e.erase x).image c)
      ↑(star (completeParts r c U) x) ↑(powersetCard (r-1) (univ.erase (c x))) :=
    fun _ h => (star_erase h).2
  rw [degree,card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun S hS => ?_
  rw [← transversals_card c U S]
  obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hS
  have miss : c x ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
  have avoids (e : Finset V) (h : e ∈ transversals c U S) : x ∉ e := by
    intro he
    exact miss (mem_image_of_mem c he |> fun e' => (mem_transversals.mp h).2.2 ▸ e')
  symm
  refine card_bij (fun e _ => insert x e) ?_ ?_ ?_
  · intro e he
    obtain ⟨hu,inj,_⟩ := mem_transversals.mp (transversal_insert hx he miss)
    apply mem_filter.mpr
    constructor
    · refine mem_filter.mpr ⟨mem_completeParts.mpr ⟨hu,?_,inj⟩,mem_insert_self x e⟩
      rw [card_insert_of_notMem (avoids e he),transversals_card_eq he,hcard]
      omega
    · rw [erase_insert (avoids e he)]
      exact (mem_transversals.mp he).2.2
  · intro e he d hd eq
    have e' := congrArg (fun s : Finset V => s.erase x) eq
    simpa only [erase_insert (avoids e he),erase_insert (avoids d hd)] using e'
  · intro e he
    obtain ⟨hs,eq⟩ := mem_filter.mp he
    exact ⟨e.erase x,eq ▸ (star_erase hs).1,insert_erase (mem_filter.mp hs).2⟩

end
end YanPengSparsePerfection.Turan
