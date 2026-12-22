import Conjectures.UlamGlue

/-! Two ways to find a common piece. Matchings pair edge by edge, and
common pieces in links lift by adjoining their centers. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}

omit [DecidableEq V] in
theorem hit_match {r : ℕ} (pr : 0 < r) (fa : ∀ e ∈ F, e.card = r)
    (gb : ∀ e ∈ G, e.card = r) (fs : F ⊆ A) (gs : G ⊆ B)
    (xf : Matching F) (xg : Matching G) (fh : h ≤ F.card) (gh : h ≤ G.card) :
    Hit A B h := by
  classical
  obtain ⟨f,hf⟩ := xf.index fa fh
  obtain ⟨g,hg⟩ := xg.index gb gh
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  let L := fun i : Fin h => univ.image fun j => f (i,j)
  have inj : Injective L := by
    intro i j eq
    have mem : f (i,⟨0,pr⟩) ∈ L j := eq ▸ mem_image.mpr ⟨_,mem_univ _,rfl⟩
    obtain ⟨w,_,ew⟩ := mem_image.mp mem
    exact (congrArg Prod.fst (f.injective ew)).symm
  refine ⟨univ.image L,?_,p,?_,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact fs (hf i)
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  have eq : (L i).map p.toEmbedding = univ.image fun j => g (i,j) := by
    rw [map_eq_image]
    simp [L,image_image,Function.comp_def,hp]
  rw [eq]
  exact gs (hg i)

theorem Hit.lift (a : Hit (link A x) (link B y) z) : Hit A B z := by
  obtain ⟨F,sub,p,into,large⟩ := a
  have sep : Disjoint (supp F) {x} := by
    apply disjoint_singleton_right.mpr
    intro hx
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hx
    exact (mem_link.mp (sub he)).1 h
  have apart : ∀ u ∈ supp F, ∀ v ∈ ({x} : Finset V), p u ≠ Equiv.swap x y v := by
    intro u hu v hv
    obtain ⟨e,he,h⟩ := mem_biUnion.mp hu
    rw [mem_singleton.mp hv,Equiv.swap_apply_left]
    exact fun eq => (mem_link.mp (into e he)).1 (mem_map.mpr ⟨u,h,eq⟩)
  obtain ⟨q,agree,extra⟩ := splice sep apart
  have eq : q x = y := (extra x (mem_singleton_self _)).trans (Equiv.swap_apply_left _ _)
  have inj : Set.InjOn (fun e => insert x e) (F : Set (Finset V)) := by
    intro e he f hf equal
    have er := congrArg (fun s : Finset V => s.erase x) equal
    simpa only [erase_insert (mem_link.mp (sub he)).1,erase_insert (mem_link.mp (sub hf)).1] using er
  refine ⟨F.image (fun e => insert x e),?_,q,?_,by rwa [card_image_of_injOn inj]⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    exact (mem_link.mp (sub hf)).2
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_image.mp he
  rw [map_insert,Equiv.coe_toEmbedding,eq,mapped f (fun u hu => agree u (cover hf hu))]
  exact (mem_link.mp (into f hf)).2

end
end Ulam.Duo
