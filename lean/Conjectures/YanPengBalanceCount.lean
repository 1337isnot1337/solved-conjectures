import Conjectures.YanPengBalanceDefs

/-! For prescribed distinct colors there are exactly as many crossing
sets as choices of one vertex from each corresponding class. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r q : ℕ} {c : V → Fin q}
  {U e : Finset V} {x : V} {S : Finset (Fin q)}

def transversals (c : V → Fin q) (U : Finset V) (S : Finset (Fin q)) :=
  U.powerset.filter fun (e : Finset V) => Set.InjOn c ↑e ∧ e.image c = S

omit [DecidableEq V] in
theorem mem_transversals :
    e ∈ transversals c U S ↔ e ⊆ U ∧ Set.InjOn c ↑e ∧ e.image c = S := by
  simp only [transversals,mem_filter,mem_powerset]

omit [DecidableEq V] in
theorem transversals_card_eq (h : e ∈ transversals c U S) : e.card = S.card := by
  obtain ⟨_,inj,eq⟩ := mem_transversals.mp h
  rw [← eq,card_image_of_injOn inj]

theorem transversal_insert (hx : x ∈ U) (he : e ∈ transversals c U S) (miss : c x ∉ S) :
    insert x e ∈ transversals c U (insert (c x) S) := by
  obtain ⟨hu,inj,eq⟩ := mem_transversals.mp he
  have hn : c x ∉ e.image c := by rw [eq]; exact miss
  have ne : x ∉ e := fun h => hn (mem_image_of_mem _ h)
  refine mem_transversals.mpr ⟨insert_subset hx hu,?_,by rw [image_insert,eq]⟩
  rw [coe_insert,Set.injOn_insert ne]
  exact ⟨inj,fun h => hn (mem_image.mpr h)⟩

theorem transversal_erase (hx : x ∈ e) (he : e ∈ transversals c U S) :
    e.erase x ∈ transversals c U (S.erase (c x)) := by
  obtain ⟨hu,inj,rfl⟩ := mem_transversals.mp he
  refine mem_transversals.mpr ⟨(erase_subset _ _).trans hu,inj.mono (erase_subset _ _),?_⟩
  ext i
  simp only [mem_image,mem_erase]
  constructor
  · rintro ⟨y,⟨hne,hy⟩,rfl⟩
    exact ⟨fun e => hne (inj hy hx e),y,hy,rfl⟩
  · rintro ⟨hne,y,hy,rfl⟩
    exact ⟨y,⟨fun e => hne (congrArg c e),hy⟩,rfl⟩

theorem transversals_card (c : V → Fin q) (U : Finset V) (S : Finset (Fin q)) :
    (transversals c U S).card = ∏ i ∈ S, (part c U i).card := by
  induction S using Finset.induction_on with
  | empty =>
    have he : transversals c U ∅ = {∅} := by
      ext e
      simp [mem_transversals]
      exact ⟨fun h => h.2.2,by rintro rfl; simp⟩
    simp [he]
  | @insert i S hi ih =>
    rw [prod_insert hi,← ih,← card_product]
    symm
    have props (p : V × Finset V) (hp : p ∈ part c U i ×ˢ transversals c U S) :
        p.1 ∈ U ∧ c p.1 = i ∧ p.2 ∈ transversals c U S ∧ p.1 ∉ p.2 := by
      obtain ⟨hx,h⟩ := mem_product.mp hp
      obtain ⟨hu,hc⟩ := mem_filter.mp hx
      refine ⟨hu,hc,h,fun e => hi ?_⟩
      rw [← (mem_transversals.mp h).2.2]
      exact mem_image.mpr ⟨p.1,e,hc⟩
    refine card_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu,hc,h,_⟩ := props p hp
      rw [← hc]
      exact transversal_insert hu h (by rwa [hc])
    · rintro ⟨x,e⟩ hp ⟨y,f⟩ hq eq
      obtain ⟨_,hx,he,hne⟩ := props _ hp
      obtain ⟨_,hy,hf,hnf⟩ := props _ hq
      change insert x e = insert y f at eq
      have hxy : x = y := by
        have hx' : x ∈ insert y f := eq ▸ mem_insert_self x e
        rcases mem_insert.mp hx' with hy'|hl
        · exact hy'
        · exfalso
          apply hi
          rw [← (mem_transversals.mp hf).2.2]
          exact mem_image.mpr ⟨x,hl,hx⟩
      subst y
      have es := congrArg (fun s : Finset V => s.erase x) eq
      change x ∉ e at hne
      change x ∉ f at hnf
      simpa [erase_insert hne,erase_insert hnf] using es
    · intro e he
      obtain ⟨hu,_,him⟩ := mem_transversals.mp he
      obtain ⟨x,hx,hc⟩ := mem_image.mp (show i ∈ e.image c by rw [him]; simp)
      have h' := transversal_erase hx he
      rw [hc,erase_insert hi] at h'
      exact ⟨(x,e.erase x),mem_product.mpr ⟨mem_filter.mpr ⟨hu hx,hc⟩,h'⟩,insert_erase hx⟩

theorem completeParts_card (r : ℕ) (c : V → Fin q) (U : Finset V) :
    (completeParts r c U).card = ∑ S ∈ powersetCard r univ, ∏ i ∈ S, (part c U i).card := by
  have maps : (↑(completeParts r c U) : Set (Finset V)).MapsTo (fun (e : Finset V) => e.image c)
      ↑(powersetCard r (univ : Finset (Fin q))) := by
    intro e he
    obtain ⟨_,hc,inj⟩ := mem_completeParts.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _,by rwa [card_image_of_injOn inj]⟩
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun S hs => ?_
  rw [← transversals_card c U S]
  congr 1
  ext e
  rw [mem_filter,mem_completeParts,mem_transversals]
  constructor
  · exact fun ⟨⟨hu,_,inj⟩,eq⟩ => ⟨hu,inj,eq⟩
  · rintro ⟨hu,inj,eq⟩
    exact ⟨⟨hu,by rw [← card_image_of_injOn inj,eq,(mem_powersetCard.mp hs).2],inj⟩,eq⟩

end
end YanPengSparsePerfection.Turan
