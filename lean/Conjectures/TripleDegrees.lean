import Conjectures.TripleBridge

open Finset

namespace PackingBoundedCodegree
open scoped Classical
noncomputable section

universe u v

theorem triple_comap {V : Type u} {W : Type v} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {F : SimpleGraph V} [DecidableRel F.Adj]
    {t : ℕ} (hc : TripleCodegreeLE F t) (e : W ≃ V) : TripleCodegreeLE (F.comap e) t := by
  intro x y z xy xz yz
  apply le_trans _ (hc (e x) (e y) (e z) (e.injective.ne xy)
    (e.injective.ne xz) (e.injective.ne yz))
  apply card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  simp only [Finset.mem_coe,mem_inter,SimpleGraph.mem_neighborFinset,
    SimpleGraph.comap_adj] at hi ⊢
  exact hi
end
end PackingBoundedCodegree
