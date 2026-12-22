import Conjectures.YanPengSymLabels

/-! The represented subgraph on a saturated set is F-free. Every
blow-up edge is a transversal over one of its edges. -/

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t q : ℕ}
  {G : Graph V} {F : Graph (Fin t)} {p p' : V → V} {W U e : Finset V} {x y : V}


structure QuotientData (r : ℕ) (F : Graph (Fin t)) (E : Graph V) (W : Finset V)
    (c : V → Fin q) (H : Graph (Fin q)) : Prop where
  uniform : IsUniform r H
  free : ¬ Embeds F H
  onW : On E W
  cross : Crossing c E
  edges : ∀ e ∈ E, e.image c ∈ H
  used : ∀ i, (part c W i).Nonempty

theorem BL_quotient (ug : IsUniform r G) (weak : WeakFree F G)
    (sat : Saturated G W p) (ne : W.Nonempty) :
    ∃ q, ∃ c : V → Fin q, ∃ H, QuotientData r F (BL r W G p) W c H := by
  obtain ⟨q,a,c,hc,used⟩ := BL_labels p ne
  have cross : Crossing c (BL r W G p) := by
    intro e he x hx y hy h
    have sub := BL_on r W G p e he
    exact BL_inj ug he hx hy ((hc x (sub hx)).symm.trans
      ((congrArg a h).trans (hc y (sub hy))))
  refine ⟨q,c,labeled r a G,labeled_uniform _ _ _,?_,BL_on _ _ _ _,cross,?_,used⟩
  · intro emb
    obtain ⟨φ,core⟩ := labeled_embeds emb
    apply weak _ core
    intro i j ne'
    obtain ⟨x,hx⟩ := used (φ i)
    obtain ⟨y,hy⟩ := used (φ j)
    obtain ⟨mx,ex⟩ := mem_filter.mp hx
    obtain ⟨my,ey⟩ := mem_filter.mp hy
    have diff : a (φ i) ≠ a (φ j) := core.1.ne ne'
    change Covered G (a (φ i)) (a (φ j))
    rw [← ex,← ey,hc x mx,hc y my] at diff ⊢
    exact sat x mx y my diff
  intro e he
  obtain ⟨sub,size,edge⟩ := mem_BL.mp he
  refine mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,(card_image_of_injOn (cross e he)).trans size⟩,?_⟩
  rw [map_eq_image,image_image,show e.image (a ∘ c) = e.image p from
    image_congr (fun x hx => hc x (sub hx))]
  exact edge

end
end YanPengSparsePerfection.Turan
