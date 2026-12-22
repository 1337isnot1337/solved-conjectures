import Conjectures.YanPengBalanceMatch

namespace YanPengSparsePerfection.Turan
open Finset

variable {V W : Type} [Fintype V] [Fintype W] {q : ℕ} {c : V → Fin q} {d : W → Fin q}

theorem Balanced.equiv (hc : Balanced c univ) (hd : Balanced d univ) (hq : 0 < q)
    (size : Fintype.card V = Fintype.card W) :
    ∃ f : V ≃ W, ∃ e : Equiv.Perm (Fin q), ∀ x, d (f x) = e (c x) := by
  classical
  obtain ⟨e,h⟩ := match_sizes (x := fun i => (part c univ i).card)
    (y := fun i => (part d univ i).card) hq (by rw [sum_parts,sum_parts,card_univ,card_univ,size])
    hc hd
  let g := e.symm ∘ d
  have he (i : Fin q) :
      Fintype.card {x // c x = i} = Fintype.card {y // g y = i} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have hh : (univ.filter fun y => g y = i) = part d univ (e i) := by
      refine filter_congr fun y _ => ?_
      exact e.symm_apply_eq
    rw [hh]
    exact (h i).symm
  let u (i : Fin q) : {x // c x = i} ≃ {y // g y = i} := Fintype.equivOfCardEq (he i)
  refine ⟨Equiv.ofFiberEquiv u,e,fun x => ?_⟩
  exact e.symm_apply_eq.mp (Equiv.ofFiberEquiv_map u x)

end YanPengSparsePerfection.Turan
