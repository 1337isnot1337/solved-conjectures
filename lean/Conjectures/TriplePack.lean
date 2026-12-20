import Conjectures.TripleDegrees

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section

universe u v

open Real

theorem all_universes (large : Large) (t : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type u} {W : Type v} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W] (F : SimpleGraph V) (H : SimpleGraph W)
      [DecidableRel F.Adj] [DecidableRel H.Adj]
      (n D d : ℕ), Fintype.card V = n → Fintype.card W = n → 1 ≤ D → 1 ≤ d →
      (∀ x, F.degree x ≤ D) → (∀ y, H.degree y ≤ d) → TripleCodegreeLE F t →
      (D:ℝ)+1+C*D*d/log ((D:ℝ)+2) ≤ n → Packs F H := by
  obtain ⟨C,pos,bound⟩ := equal_orders large ht
  refine ⟨C,pos,?_⟩
  intro V W _ _ _ _ F H _ _ n D d hv hw hD hd hF hH hc size
  let e := (Fintype.equivFin V).symm
  let f := (Fintype.equivFin W).symm
  have capF (x) : (F.comap e).degree x ≤ D :=
    ((SimpleGraph.Iso.comap e F).degree_eq x).symm.le.trans (hF _)
  have capH (y) : (H.comap f).degree y ≤ d :=
    ((SimpleGraph.Iso.comap f H).degree_eq y).symm.le.trans (hH _)
  obtain ⟨σ,pack⟩ := bound (F.comap e) (H.comap f) D d (by simp only [Fintype.card_fin,hv,hw])
    hD hd capF capH (triple_comap hc e) (by rwa [Fintype.card_fin,hv])
  refine ⟨e.symm.trans (σ.trans f),?_⟩
  intro x y adj
  apply pack (e.symm x) (e.symm y)
  rwa [SimpleGraph.comap_adj,e.apply_symm_apply,e.apply_symm_apply]
end
end PackingBoundedCodegree
