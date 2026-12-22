import Conjectures.YanPengBalanceEquiv
import Conjectures.YanPengBalanceBound

namespace YanPengSparsePerfection.Turan
open Finset

variable {V W : Type} [Fintype V] [Fintype W] {q r : ℕ} {c : V → Fin q}
  {d : W → Fin q} {G : Graph V}

/-- An isomorphism of the complete balanced graphs, expressed by a
bijection carrying edges to edges in both directions. -/
theorem Balanced.iso (hc : Balanced c univ) (hd : Balanced d univ) (hq : 0 < q)
    (size : Fintype.card V = Fintype.card W) (r : ℕ) :
    ∃ f : V ≃ W, ∀ E, E ∈ completeParts r c univ ↔
      E.map f.toEmbedding ∈ completeParts r d univ := by
  obtain ⟨f,e,h⟩ := hc.equiv hd hq size
  refine ⟨f,fun E => ?_⟩
  rw [mem_completeParts,mem_completeParts,card_map]
  constructor
  · rintro ⟨_,he,inj⟩
    refine ⟨subset_univ _,he,?_⟩
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    change d (f a) = d (f b) at eq
    rw [h,h] at eq
    rw [inj ha hb (e.injective eq)]
  · rintro ⟨_,he,inj⟩
    refine ⟨subset_univ _,he,?_⟩
    intro x hx y hy eq
    apply f.injective
    exact inj (mem_map_of_mem f.toEmbedding hx) (mem_map_of_mem f.toEmbedding hy)
      ((h x).trans ((congrArg e eq).trans (h y).symm))

theorem partite_iso (hr : 3 ≤ r) (hq : r ≤ q) (hs : q ≤ Fintype.card V)
    (hd : Balanced d univ) (size : Fintype.card V = Fintype.card W)
    (hu : IsUniform r G) (hp : Partite q G)
    (he : G.card = (completeParts r d univ).card) :
    ∃ f : V ≃ W, ∀ E, E ∈ G ↔ E.map f.toEmbedding ∈ completeParts r d univ := by
  obtain ⟨b,hb⟩ := exists_balanced (by omega : 0 < q) (univ : Finset V)
  have eq := hb.same hd (by rw [card_univ,card_univ,size]) r
  obtain ⟨c',hc',eq'⟩ := (partite_bound hr hq (by simpa using hs) hb hu
    (fun _ _ => subset_univ _) hp).2 (he.trans eq.symm)
  rw [eq']
  exact hc'.iso hd (by omega) size r

end YanPengSparsePerfection.Turan
