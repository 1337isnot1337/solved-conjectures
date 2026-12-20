import Conjectures.TripleCombine

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section



open Real

/-- Transfer the bound to arbitrary finite vertex sets of equal cardinality. -/
theorem equal_orders (large : Large) {t : ℕ} (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (F : SimpleGraph V) (H : SimpleGraph W) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (D d : ℕ), Fintype.card W = Fintype.card V → 1 ≤ D → 1 ≤ d →
      (∀ v, F.degree v ≤ D) → (∀ w, H.degree w ≤ d) → TripleCodegreeLE F t →
      (D:ℝ)+1+C*D*d/log ((D:ℝ)+2) ≤ Fintype.card V → Packs F H := by
  obtain ⟨C,pos,bound⟩ := combine large ht
  refine ⟨C,pos,?_⟩
  intro V W _ _ _ _ F H _ _ D d hcard hD hd hF hH hc size
  let e := Fintype.equivOfCardEq hcard.symm
  have cap (x : V) : (H.comap e).degree x ≤ d :=
    ((SimpleGraph.Iso.comap e H).degree_eq x).symm.le.trans (hH _)
  obtain ⟨σ,pack⟩ := bound F (H.comap e) D d hD hd hF cap hc size
  exact ⟨σ.trans e,fun x y adj => pack x y adj⟩
end
end PackingBoundedCodegree
